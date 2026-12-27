"""
CCR & Sweep alert bot for XAUUSD and EURUSD on 3H, 4H and 1D candles.

Patterns (same rules as the Pine script):
  Sweep Buy  : prev red,   low < prev low,   close > prev close, green candle, body < 50% of range
  Sweep Sell : prev green, high > prev high, close < prev close, red candle,   body < 50% of range
  Bear CCR   : prev red,   high > prev high, red candle
  Bull CCR   : prev green, low < prev low,   green candle

Alerts go to Telegram 5 minutes before the candle closes and/or just after it closes.
Run it every 5 minutes (see bot.yml).

Usage:
  python bot.py --mode run     normal check (default)
  python bot.py --mode test    send a test message to Telegram

Secrets needed: TELEGRAM_TOKEN, TELEGRAM_CHAT_ID
"""

import argparse
import json
import os
import sys
from datetime import datetime
from zoneinfo import ZoneInfo

import pandas as pd
import requests
import yfinance as yf

# ---------------------------------------------------------------- settings
# Name shown in alerts -> Yahoo Finance symbol.
# Gold uses spot gold (XAUUSD=X). If it gives bad or missing data, change it to "GC=F" (gold futures).
SYMBOLS = {"XAUUSD": "XAUUSD=X", "EURUSD": "EURUSD=X"}
DECIMALS = {"XAUUSD": 2, "EURUSD": 5}

# Timeframe label -> candle length in hours
TIMEFRAMES = {"3H": 3, "4H": 4, "1D": 24}

# "before_close", "after_close" or "both"
ALERT_MODE = "both"
BEFORE_MIN = 5    # alert when this many minutes (or fewer) are left in the candle
AFTER_MIN = 15    # after-close alert is allowed for this many minutes after the close

# Candles start at 17:00 New York time (matches most forex brokers' 4H and daily candles)
DAY_START_NY_HOUR = 17
NY = ZoneInfo("America/New_York")

STATE_FILE = "state.json"
MAX_STATE_KEYS = 500


# ---------------------------------------------------------------- pattern logic
def detect_pattern(cur, prev):
    """Return the pattern name for the (previous, current) candle pair, or None."""
    o, h, l, c = cur["Open"], cur["High"], cur["Low"], cur["Close"]
    po, ph, pl, pc = prev["Open"], prev["High"], prev["Low"], prev["Close"]

    rng = h - l
    borat = abs(c - o) * 100.0 / rng if rng != 0 else 0.0

    if pc < po and l < pl and c > pc and c > o and borat < 50:
        return "Sweep Buy"
    if pc > po and h > ph and c < pc and c < o and borat < 50:
        return "Sweep Sell"
    if pc < po and h > ph and c < o:
        return "Bear CCR"
    if pc > po and l < pl and c > o:
        return "Bull CCR"
    return None


# ---------------------------------------------------------------- data
def fetch_hourly(yf_symbol):
    """Download 1h candles and move them to a 'shifted New York clock' where a candle day starts at 00:00."""
    df = yf.download(yf_symbol, period="60d", interval="1h", auto_adjust=False, progress=False)
    if df is None or df.empty:
        return None
    if isinstance(df.columns, pd.MultiIndex):
        df.columns = df.columns.get_level_values(0)
    df = df[["Open", "High", "Low", "Close"]].dropna()
    idx = df.index
    if idx.tz is None:
        idx = idx.tz_localize("UTC")
    df.index = idx.tz_convert(NY).tz_localize(None) - pd.Timedelta(hours=DAY_START_NY_HOUR)
    return df.sort_index()


def resample_candles(df, hours):
    return (
        df.resample(f"{hours}h")
        .agg({"Open": "first", "High": "max", "Low": "min", "Close": "last"})
        .dropna()
    )


# ---------------------------------------------------------------- state and telegram
def load_state():
    """Return the list of alerts already sent. Anything that is not a list (e.g. the old bot's file) is ignored."""
    try:
        with open(STATE_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return []
    return data if isinstance(data, list) else []


def save_state(keys):
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(keys[-MAX_STATE_KEYS:], f, indent=1)


def send_telegram(text):
    token = (os.environ.get("TELEGRAM_TOKEN") or os.environ.get("TELEGRAM_BOT_TOKEN") or "").strip()
    chat_id = (os.environ.get("TELEGRAM_CHAT_ID") or "").strip()
    if not token or not chat_id:
        print("Missing TELEGRAM_TOKEN or TELEGRAM_CHAT_ID")
        sys.exit(1)
    r = requests.post(
        f"https://api.telegram.org/bot{token}/sendMessage",
        data={"chat_id": chat_id, "text": text},
        timeout=20,
    )
    r.raise_for_status()


# ---------------------------------------------------------------- main
def run_check():
    now_ny = datetime.now(NY).replace(tzinfo=None)
    now = pd.Timestamp(now_ny) - pd.Timedelta(hours=DAY_START_NY_HOUR)  # shifted clock
    minute_of_day = now.hour * 60 + now.minute

    # Which timeframes are near a candle close right now?
    jobs = []  # (label, hours, kind, bar_start)
    for label, hours in TIMEFRAMES.items():
        period = hours * 60
        mod = minute_of_day % period
        cur_start = now.floor("min") - pd.Timedelta(minutes=mod)
        if ALERT_MODE in ("before_close", "both") and mod >= period - BEFORE_MIN:
            jobs.append((label, hours, "before", cur_start))
        if ALERT_MODE in ("after_close", "both") and mod <= AFTER_MIN:
            jobs.append((label, hours, "after", cur_start - pd.Timedelta(hours=hours)))

    state = load_state()

    if not jobs:
        print("No candle close nearby, nothing to do.")
        save_state(state)
        return

    sent = set(state)

    for name, yf_symbol in SYMBOLS.items():
        hourly = fetch_hourly(yf_symbol)
        if hourly is None:
            print(f"{name}: no data")
            continue
        # skip if market is closed / data is stale
        if now - hourly.index[-1] > pd.Timedelta(hours=2, minutes=AFTER_MIN):
            print(f"{name}: data is stale, market probably closed")
            continue

        for label, hours, kind, bar_start in jobs:
            bars = resample_candles(hourly, hours)
            if bar_start not in bars.index:
                continue
            pos = bars.index.get_loc(bar_start)
            if pos < 1:
                continue
            pat = detect_pattern(bars.iloc[pos], bars.iloc[pos - 1])
            if pat is None:
                continue

            key = f"{name}|{label}|{bar_start}|{pat}|{kind}"
            if key in sent:
                continue

            price = f"{bars.iloc[pos]['Close']:.{DECIMALS.get(name, 5)}f}"
            icon = "🟢" if pat in ("Sweep Buy", "Bull CCR") else "🔴"
            if kind == "before":
                when = f"{BEFORE_MIN} min before candle close (candle can still change)"
            else:
                when = "candle closed"
            send_telegram(f"{icon} {name} {label} | {pat}\n{when}\nPrice: {price}")
            print("Sent:", key)
            state.append(key)
            sent.add(key)

    save_state(state)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", default="run", choices=["run", "test"])
    args = parser.parse_args()

    if args.mode == "test":
        send_telegram("✅ Test message: CCR & Sweep alert bot is working.")
        print("Test message sent.")
        return
    run_check()


if __name__ == "__main__":
    main()
