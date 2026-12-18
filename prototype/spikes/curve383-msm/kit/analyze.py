#!/usr/bin/env python3
# Usage: python3 -I analyze.py <bench log> [...]   Prints median/IQR table and 383/255 ratios (plain ratios of medians).
import sys, re
rows = {}
for f in sys.argv[1:]:
    for line in open(f):
        if not line.startswith("BENCH "):
            continue
        kv = dict(t.split("=", 1) for t in line.split()[1:])
        n = int(kv["n"]) if "n" in kv else 0
        rows[(kv["curve"], kv["op"], n)] = (float(kv["median_ns"]), float(kv["q1_ns"]), float(kv["q3_ns"]), int(kv["runs"]))
keys = sorted({(o, n) for (_, o, n) in rows}, key=lambda k: ({"fieldmul": 0, "padd": 1, "pdbl": 2, "msm": 3}[k[0]], k[1]))
curves = ["helios255", "helios383", "selene255", "selene383"]
print("| op | n | curve | median_ns | q1_ns | q3_ns | IQR_ns | runs |\n|---|---|---|---|---|---|---|---|")
for o, n in keys:
    for c in curves:
        if (c, o, n) in rows:
            m, a, b, r = rows[(c, o, n)]
            print(f"| {o} | {n or ''} | {c} | {m:.2f} | {a:.2f} | {b:.2f} | {b-a:.2f} | {r} |")
print("\n| op | n | helios383/helios255 | selene383/selene255 |\n|---|---|---|---|")
for o, n in keys:
    r = []
    for c in ("helios", "selene"):
        x, y = rows.get((c + "383", o, n)), rows.get((c + "255", o, n))
        r.append(f"{x[0]/y[0]:.3f}" if x and y else "n/a")
    print(f"| {o} | {n or ''} | {r[0]} | {r[1]} |")
