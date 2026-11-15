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
import bisect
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

TF_SECONDS = {"15m": 900, "30m": 1800, "45m": 2700, "1h": 3600, "4h": 14400}
# smaller time frame whose CLOSE confirms a break early (same idea as the Pine script): 1h <- 15m, 4h <- 1h
LOWER_TF = {"1h": ["15m"], "4h": ["45m", "1h"]}
# timeframe -> (Yahoo interval, Yahoo range). 4h is built from 1h candles.
YAHOO = {
    "15m": ("15m", "59d"),
    "30m": ("30m", "30d"),
    "45m": ("15m", "59d"),  # built from 15m candles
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
def scan(candles, p, ltf=None, tf_sec=0, partial_last=False):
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
    signal_on = "close"  # a signal always needs a candle BODY CLOSE beyond the line (wick touches never trigger)
    use_own = bool(p.get("use_own_close", True))
    wait_bars = int(p.get("wait_bars", 3))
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
    # ltf = list of (closed smaller-time-frame candles, their length in seconds); any one of them closing beyond the line counts
    use_ltf = bool(p.get("use_ltf", True)) and bool(ltf) and tf_sec > 0
    ltf_t = [[x["t"] for x in src] for src, _ in ltf] if use_ltf else []

    def first_ltf_close(t, side, level):
        """First closed smaller-time-frame candle inside host candle t that closed beyond the level -> its close time."""
        start = candles[t]["t"]
        best = None
        for si, (src, src_sec) in enumerate(ltf):
            i = bisect.bisect_left(ltf_t[si], start)
            while i < len(src) and src[i]["t"] < start + tf_sec:
                c = src[i]["c"]
                if (side == 1 and c > level) or (side == 2 and c < level):
                    tc = src[i]["t"] + src_sec
                    best = tc if best is None else min(best, tc)
                    break
                i += 1
        return best

    for t in range(n):
        # 1) watch existing zones
        for z in list(zones):
            done = False
            if t - z["born"] > max_age:
                done = True
            elif z["wicked"] and t - z["wick_idx"] >= wait_bars:
                done = True  # the wick crossed the line more than wait_bars candles ago and no body closed beyond it: no signal any more
            elif z["side"] == 1:  # supply -> BUY above the base high
                wick = H[t] > z["level"]
                host_closed = not (partial_last and t == n - 1)
                close_break = use_own and host_closed and C[t] > z["level"]
                if wick and not z["wicked"]:
                    z["wicked"] = True
                    z["wick_idx"] = t
                early = first_ltf_close(t, 1, z["level"]) if (use_ltf and signal_on == "close") else None
                if (close_break or early):
                    times = [x for x in (early, candles[t]["t"] + tf_sec if close_break else None) if x]
                    signals.append({"side": "BUY", "idx": t, "level": z["level"],
                                    "level_idx": z["level_idx"], "wick_idx": z["wick_idx"],
                                    "time": min(times) if times else candles[t]["t"] + tf_sec})
                    done = True
            else:  # demand -> SELL below the base low
                wick = L[t] < z["level"]
                host_closed = not (partial_last and t == n - 1)
                close_break = use_own and host_closed and C[t] < z["level"]
                if wick and not z["wicked"]:
                    z["wicked"] = True
                    z["wick_idx"] = t
                early = first_ltf_close(t, 2, z["level"]) if (use_ltf and signal_on == "close") else None
                if (close_break or early):
                    times = [x for x in (early, candles[t]["t"] + tf_sec if close_break else None) if x]
                    signals.append({"side": "SELL", "idx": t, "level": z["level"],
                                    "level_idx": z["level_idx"], "wick_idx": z["wick_idx"],
                                    "time": min(times) if times else candles[t]["t"] + tf_sec})
                    done = True
            if done:
                zones.remove(z)

        if t <= first or (partial_last and t == n - 1):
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
def pick_alerts(signals, now, lookback_seconds, sent, name, tf):
    """Signals confirmed within the lookback window that were not sent before (sent = dict key -> time)."""
    fresh = []
    for s in signals:
        if now - s["time"] > lookback_seconds or s["time"] > now + 60:
            continue
        key = "%s|%s|%s|%s|%s" % (name, tf, s["side"], round(s["level"], 5), s["time"])
        if key in sent:
            continue
        s = dict(s)
        s["key"] = key
        fresh.append(s)
    return fresh


def fmt_price(x):
    return "%.5f" % x if x < 100 else "%.2f" % x


def fmt_time(epoch, tz):
    return datetime.fromtimestamp(epoch, tz=timezone.utc).astimezone(tz).strftime("%d %b %Y %H:%M")


def build_message(name, tf, sig, tf_seconds, tz, tzname):
    buy = sig["side"] == "BUY"
    emoji = "\U0001F7E2" if buy else "\U0001F534"
    zone = "Rally-Base-Drop high" if buy else "Drop-Base-Rally low"
    way = "above" if buy else "below"
    return "%s %s | %s %s\nBreak %s %s (%s)\nConfirmed: %s %s" % (
        emoji, sig["side"], name, tf, way, fmt_price(sig["level"]), zone, fmt_time(sig["time"], tz), tzname)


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
def load_tf(symbol, tf, cfg, now, cache):
    """Candles of one time frame (4h is built from 1h, 45m from 15m). Includes the forming candle."""
    interval, rng = YAHOO[tf]
    k = (symbol, interval)
    if k not in cache:
        cache[k] = fetch_yahoo(symbol, interval, rng)
    raw = cache[k]
    if tf == "4h":
        raw = resample(raw, TF_SECONDS[tf], int(cfg.get("resample_offset_hours", 1) * 3600))
    if tf == "45m":
        raw = resample(raw, TF_SECONDS[tf], int(cfg.get("offset_45m_minutes", 0) * 60))
    return raw


def load_pair(pair, cfg, now, cache):
    tf = pair["timeframe"]
    if tf not in TF_SECONDS:
        raise RuntimeError("unsupported timeframe %s (use one of %s)" % (tf, ", ".join(TF_SECONDS)))
    tf_sec = TF_SECONDS[tf]
    raw = load_tf(pair["symbol"], tf, cfg, now, cache)
    partial = bool(raw) and raw[-1]["t"] + tf_sec > now
    ltf = []
    if cfg.get("use_lower_tf", True):
        for lt in LOWER_TF.get(tf, []):
            ltf.append((completed_only(load_tf(pair["symbol"], lt, cfg, now, cache), TF_SECONDS[lt], now), TF_SECONDS[lt]))
    return raw, tf_sec, partial, ltf


STATE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "state.json")


def load_state():
    try:
        with open(STATE_FILE, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:  # noqa: BLE001
        return {}


def save_state(sent, now):
    keep = {k: v for k, v in sent.items() if now - v < 4 * 86400}
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(keep, f, indent=0)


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
    lookback = int(cfg.get("alert_lookback_minutes", 180) * 60)
    sent = load_state()
    cache = {}
    params = {
        "min_body_pct": cfg.get("min_body_pct", 50),
        "max_base": cfg.get("max_base", 6),
        "base_inside": cfg.get("base_inside", True),
        "strict_baseless": cfg.get("strict_baseless", False),
        "use_own_close": cfg.get("use_own_close", True),
        "wait_bars": cfg.get("wait_bars", 3),
        "max_age_bars": cfg.get("max_age_bars", 300),
        "use_ltf": cfg.get("use_lower_tf", True),
    }
    failures = 0
    for pair in cfg["pairs"]:
        label = "%s %s" % (pair["name"], pair["timeframe"])
        try:
            candles, tf_sec, partial, ltf = load_pair(pair, cfg, now, cache)
            signals, open_zones = scan(candles, params, ltf, tf_sec, partial)
        except Exception as e:  # noqa: BLE001
            print("ERROR %s: %s" % (label, e))
            failures += 1
            continue
        print("%s: %d candles, %d open zones, %d signals in data"
              % (label, len(candles), open_zones, len(signals)))

        if args.mode == "history":
            for s in signals:
                if s["idx"] >= len(candles) - args.history_bars:
                    print("   %s confirmed %s %s  level %s" % (
                        s["side"], fmt_time(s["time"], tz), tzname, fmt_price(s["level"])))
            continue

        for s in pick_alerts(signals, now, lookback, sent, pair["name"], pair["timeframe"]):
            msg = build_message(pair["name"], pair["timeframe"], s, tf_sec, tz, tzname)
            print("ALERT:\n" + msg)
            try:
                send_telegram(token, chat_id, msg)
                sent[s["key"]] = s["time"]
            except Exception as e:  # noqa: BLE001
                print("ERROR sending Telegram message for %s: %s" % (label, e))
                failures += 1
    if args.mode == "run":
        save_state(sent, now)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
