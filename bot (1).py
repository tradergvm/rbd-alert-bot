#!/usr/bin/env python3
"""
RBD / DBR break alert bot -> Telegram.

Same rules as the TradingView Pine script "RBD / DBR Break Line":
  * Rally leg (1+ strong bullish candles) -> base (1..max_base small candles, or none) -> drop leg (1+ strong bearish)
    = supply zone. A later candle that breaks ABOVE the base high gives a BUY.
  * Drop leg -> base -> rally leg = demand zone. A later candle that breaks BELOW the base low gives a SELL.
  * Strong candle = body above min_body_pct of its high-low range; base candle = body at or below it.

The bot only looks at CLOSED candles and only alerts for a signal on the latest closed candle.
Standard library only (no pip install needed).

Usage:
  python3 bot.py --mode run       check every pair and send new alerts to Telegram
  python3 bot.py --mode test      send a "bot is working" message
  python3 bot.py --mode history   print signals of the last N candles (no Telegram) to compare with your chart
"""
import argparse
import json
import os
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timezone
from zoneinfo import ZoneInfo

LEG_CAP = 20  # safety cap on candles in one rally/drop leg (same as the Pine script)

TF_SECONDS = {"15m": 900, "30m": 1800, "1h": 3600, "4h": 14400}
# timeframe -> (Yahoo interval, Yahoo range). 4h is built from 1h candles.
YAHOO = {
    "15m": ("15m", "30d"),
    "30m": ("30m", "30d"),
    "1h": ("60m", "60d"),
    "4h": ("60m", "60d"),
}


# ───────────────────────── data ─────────────────────────
def fetch_yahoo(symbol, interval, rng, retries=3):
    url = "https://query1.finance.yahoo.com/v8/finance/chart/%s?interval=%s&range=%s" % (
        urllib.parse.quote(symbol), interval, rng)
    last_err = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=30) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            result = data["chart"]["result"][0]
            ts = result["timestamp"]
            q = result["indicators"]["quote"][0]
            out = []
            for i, t in enumerate(ts):
                o, h, l, c = q["open"][i], q["high"][i], q["low"][i], q["close"][i]
                if None in (o, h, l, c):
                    continue
                out.append({"t": int(t), "o": float(o), "h": float(h), "l": float(l), "c": float(c)})
            if not out:
                raise RuntimeError("no candles returned")
            return out
        except Exception as e:  # noqa: BLE001 - report any failure after retries
            last_err = e
            time.sleep(2 * (attempt + 1))
    raise RuntimeError("could not fetch %s: %s" % (symbol, last_err))


def resample(candles, tf_seconds, offset_seconds):
    """Build bigger candles (e.g. 4h) from smaller ones. Bars start at offset_seconds + k * tf_seconds (UTC)."""
    groups = {}
    order = []
    for c in candles:
        key = (c["t"] - offset_seconds) // tf_seconds
        if key not in groups:
            groups[key] = {"t": key * tf_seconds + offset_seconds, "o": c["o"], "h": c["h"], "l": c["l"], "c": c["c"]}
            order.append(key)
        else:
            g = groups[key]
            g["h"] = max(g["h"], c["h"])
            g["l"] = min(g["l"], c["l"])
            g["c"] = c["c"]
    return [groups[k] for k in sorted(order)]


def completed_only(candles, tf_seconds, now):
    return [c for c in candles if c["t"] + tf_seconds <= now]


# ───────────────────────── signal engine (port of the Pine script) ─────────────────────────
def scan(candles, p):
    """Replay candles in order and return every BUY/SELL signal. Mirrors the Pine logic bar by bar."""
    n = len(candles)
    O = [c["o"] for c in candles]
    H = [c["h"] for c in candles]
    L = [c["l"] for c in candles]
    C = [c["c"] for c in candles]
    min_body = p["min_body_pct"]
    max_base = p["max_base"]
    base_inside = p["base_inside"]
    strict_baseless = p["strict_baseless"]
    signal_on = p["signal_on"]
    max_age = p["max_age_bars"]

    def body(i):
        rng = H[i] - L[i]
        return abs(C[i] - O[i]) / rng * 100.0 if rng > 0 else 0.0

    def strong_bull(i): return C[i] > O[i] and body(i) > min_body
    def strong_bear(i): return C[i] < O[i] and body(i) > min_body
    def is_base(i): return body(i) <= min_body

    zones = []
    signals = []
    first = 2 * LEG_CAP + max_base + 3

    for t in range(n):
        # 1) watch existing zones
        for z in list(zones):
            done = False
            if t - z["born"] > max_age:
                done = True
            elif z["side"] == 1:  # supply -> BUY above the base high
                wick = H[t] > z["level"]
                close_break = C[t] > z["level"]
                if wick and not z["wicked"]:
                    z["wicked"] = True
                    z["wick_idx"] = t
                if (signal_on == "close" and close_break) or (signal_on == "wick" and wick):
                    signals.append({"side": "BUY", "idx": t, "level": z["level"],
                                    "level_idx": z["level_idx"], "wick_idx": z["wick_idx"]})
                    done = True
            else:  # demand -> SELL below the base low
                wick = L[t] < z["level"]
                close_break = C[t] < z["level"]
                if wick and not z["wicked"]:
                    z["wicked"] = True
                    z["wick_idx"] = t
                if (signal_on == "close" and close_break) or (signal_on == "wick" and wick):
                    signals.append({"side": "SELL", "idx": t, "level": z["level"],
                                    "level_idx": z["level_idx"], "wick_idx": z["wick_idx"]})
                    done = True
            if done:
                zones.remove(z)

        if t <= first:
            continue

        # 2) new SUPPLY zone: rally leg - base - drop leg (current candle is a drop candle)
        if strong_bear(t):
            d = 1
            while d < LEG_CAP and strong_bear(t - d):
                d += 1
            b = 0
            while b < max_base and is_base(t - (d + b)):
                b += 1
            r = d + b
            if strong_bull(t - r):
                e = 1
                while e < LEG_CAP and strong_bull(t - (r + e)):
                    e += 1
                leg_lo = min(L[t - q] for q in range(r, r + e))
                base_low = L[t - r]
                base_hi = H[t - r]
                hi_off = r
                ok = True
                if b > 0:
                    base_low = L[t - d]
                    base_hi = H[t - d]
                    hi_off = d
                    for j in range(d, d + b):
                        base_low = min(base_low, L[t - j])
                        if H[t - j] > base_hi:
                            base_hi = H[t - j]
                            hi_off = j
                        # base wick HIGH may poke above the rally leg; base LOW must not go below it
                        if base_inside and L[t - j] < leg_lo:
                            ok = False
                    if C[t] >= base_low:
                        ok = False
                    if d > 1:
                        for o in range(1, d):
                            if C[t - o] < base_low:
                                ok = False
                else:
                    if H[t - (d - 1)] > base_hi:
                        base_hi = H[t - (d - 1)]
                        hi_off = d - 1
                    if strict_baseless:
                        if C[t] >= L[t - r]:
                            ok = False
                        if d > 1:
                            for o in range(1, d):
                                if C[t - o] < L[t - r]:
                                    ok = False
                    elif d != 1:
                        ok = False
                if ok:
                    zones.append({"side": 1, "level": base_hi, "level_idx": t - hi_off, "born": t,
                                  "wicked": False, "wick_idx": None})

        # 3) new DEMAND zone: drop leg - base - rally leg (current candle is a rally candle)
        if strong_bull(t):
            u = 1
            while u < LEG_CAP and strong_bull(t - u):
                u += 1
            b = 0
            while b < max_base and is_base(t - (u + b)):
                b += 1
            r = u + b
            if strong_bear(t - r):
                e = 1
                while e < LEG_CAP and strong_bear(t - (r + e)):
                    e += 1
                leg_hi = max(H[t - q] for q in range(r, r + e))
                base_high = H[t - r]
                base_lw = L[t - r]
                lo_off = r
                ok = True
                if b > 0:
                    base_high = H[t - u]
                    base_lw = L[t - u]
                    lo_off = u
                    for j in range(u, u + b):
                        base_high = max(base_high, H[t - j])
                        if L[t - j] < base_lw:
                            base_lw = L[t - j]
                            lo_off = j
                        # base wick LOW may poke below the drop leg; base HIGH must not go above it
                        if base_inside and H[t - j] > leg_hi:
                            ok = False
                    if C[t] <= base_high:
                        ok = False
                    if u > 1:
                        for q in range(1, u):
                            if C[t - q] > base_high:
                                ok = False
                else:
                    if L[t - (u - 1)] < base_lw:
                        base_lw = L[t - (u - 1)]
                        lo_off = u - 1
                    if strict_baseless:
                        if C[t] <= H[t - r]:
                            ok = False
                        if u > 1:
                            for q in range(1, u):
                                if C[t - q] > H[t - r]:
                                    ok = False
                    elif u != 1:
                        ok = False
                if ok:
                    zones.append({"side": 2, "level": base_lw, "level_idx": t - lo_off, "born": t,
                                  "wicked": False, "wick_idx": None})

    return signals, len(zones)


# ───────────────────────── alerts ─────────────────────────
def pick_alerts(signals, candles, tf_seconds, now, window_seconds):
    """Only the signal on the latest closed candle, and only if that candle closed recently."""
    if not candles:
        return []
    last = len(candles) - 1
    bar_end = candles[last]["t"] + tf_seconds
    if now - bar_end > window_seconds:
        return []
    return merge_same_side([s for s in signals if s["idx"] == last])


def merge_same_side(sigs):
    """One candle can break several zones. Merge them into one BUY and/or one SELL carrying all the levels."""
    merged = []
    for side in ("BUY", "SELL"):
        group = [s for s in sigs if s["side"] == side]
        if group:
            levels = sorted({s["level"] for s in group})
            merged.append({"side": side, "idx": group[0]["idx"], "level": levels[0], "levels": levels})
    return merged


def fmt_price(x):
    return "%.5f" % x if x < 100 else "%.2f" % x


def fmt_time(epoch, tz):
    return datetime.fromtimestamp(epoch, tz=timezone.utc).astimezone(tz).strftime("%d %b %Y %H:%M")


def build_message(name, tf, sig, candles, tf_seconds, tz, tzname):
    buy = sig["side"] == "BUY"
    emoji = "\U0001F7E2" if buy else "\U0001F534"
    zone = "Rally-Base-Drop high" if buy else "Drop-Base-Rally low"
    way = "above" if buy else "below"
    close_time = fmt_time(candles[sig["idx"]]["t"] + tf_seconds, tz)
    levels = sig.get("levels") or [sig["level"]]
    lvl_text = ", ".join(fmt_price(x) for x in levels)
    if len(levels) > 1:
        lvl_text += " (%d zones)" % len(levels)
    return "%s %s | %s %s\nBreak %s %s (%s)\nCandle closed: %s %s" % (
        emoji, sig["side"], name, tf, way, lvl_text, zone, close_time, tzname)


def send_telegram(token, chat_id, text):
    url = "https://api.telegram.org/bot%s/sendMessage" % token
    data = urllib.parse.urlencode({"chat_id": chat_id, "text": text}).encode("utf-8")
    try:
        with urllib.request.urlopen(urllib.request.Request(url, data=data), timeout=30) as resp:
            body = json.loads(resp.read().decode("utf-8"))
        if not body.get("ok"):
            raise RuntimeError("Telegram said: %s" % body)
    except urllib.error.HTTPError as e:
        # do not print the URL: it contains the bot token
        raise RuntimeError("Telegram HTTP error %s" % e.code) from None


# ───────────────────────── main ─────────────────────────
def load_pair_candles(pair, cfg, now):
    tf = pair["timeframe"]
    if tf not in TF_SECONDS:
        raise RuntimeError("unsupported timeframe %s (use one of %s)" % (tf, ", ".join(TF_SECONDS)))
    interval, rng = YAHOO[tf]
    raw = fetch_yahoo(pair["symbol"], interval, rng)
    tf_sec = TF_SECONDS[tf]
    if tf == "4h":
        raw = resample(raw, tf_sec, int(cfg.get("resample_offset_hours", 1) * 3600))
    return completed_only(raw, tf_sec, now), tf_sec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["run", "test", "history"], default="run")
    ap.add_argument("--config", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "config.json"))
    ap.add_argument("--history-bars", type=int, default=150)
    args = ap.parse_args()

    with open(args.config, "r", encoding="utf-8") as f:
        cfg = json.load(f)
    tzname = cfg.get("timezone", "Asia/Kolkata")
    tz = ZoneInfo(tzname)
    token = os.environ.get("TELEGRAM_TOKEN", "").strip()
    chat_id = os.environ.get("TELEGRAM_CHAT_ID", "").strip()

    if args.mode in ("run", "test") and not (token and chat_id):
        print("ERROR: TELEGRAM_TOKEN and TELEGRAM_CHAT_ID must be set (GitHub repository secrets).")
        return 1

    if args.mode == "test":
        names = ", ".join("%s %s" % (p["name"], p["timeframe"]) for p in cfg["pairs"])
        send_telegram(token, chat_id, "✅ RBD/DBR alert bot is working.\nWatching: %s" % names)
        print("Test message sent.")
        return 0

    now = int(time.time())
    window = int(cfg.get("alert_window_minutes", 55) * 60)
    params = {
        "min_body_pct": cfg.get("min_body_pct", 50),
        "max_base": cfg.get("max_base", 6),
        "base_inside": cfg.get("base_inside", True),
        "strict_baseless": cfg.get("strict_baseless", False),
        "signal_on": cfg.get("signal_on", "close"),
        "max_age_bars": cfg.get("max_age_bars", 300),
    }
    failures = 0
    for pair in cfg["pairs"]:
        label = "%s %s" % (pair["name"], pair["timeframe"])
        try:
            candles, tf_sec = load_pair_candles(pair, cfg, now)
            signals, open_zones = scan(candles, params)
        except Exception as e:  # noqa: BLE001
            print("ERROR %s: %s" % (label, e))
            failures += 1
            continue
        last_close = fmt_time(candles[-1]["t"] + tf_sec, tz)
        print("%s: %d closed candles, last closed %s %s, %d open zones, %d signals in data"
              % (label, len(candles), last_close, tzname, open_zones, len(signals)))

        if args.mode == "history":
            for s in signals:
                if s["idx"] >= len(candles) - args.history_bars:
                    print("   %s at candle closing %s %s  level %s" % (
                        s["side"], fmt_time(candles[s["idx"]]["t"] + tf_sec, tz), tzname, fmt_price(s["level"])))
            continue

        for s in pick_alerts(signals, candles, tf_sec, now, window):
            msg = build_message(pair["name"], pair["timeframe"], s, candles, tf_sec, tz, tzname)
            print("ALERT:\n" + msg)
            try:
                send_telegram(token, chat_id, msg)
            except Exception as e:  # noqa: BLE001
                print("ERROR sending Telegram message for %s: %s" % (label, e))
                failures += 1
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
