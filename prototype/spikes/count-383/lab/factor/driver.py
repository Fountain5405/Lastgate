#!/usr/bin/env python3
"""count383-factor driver. Usage: driver.py WORKDIR
Per number: gp trial division to 1e7, then GMP-ECM levels; gp ispseudoprime on every piece.
One thread per number, each running 2 ecm processes at a time (8 total). State in WORKDIR/state_<name>.json."""
import json, re, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
from math import prod

W = sys.argv[1]
P = 2**383 - 187
Q = 2**383 - 1808448902127852714856929094364657048653495778980745045745
NUMS = {"p-1": P - 1, "p+1": P + 1, "q-1": Q - 1, "q+1": Q + 1}
# (B1, curves): GMP-ECM README standard counts at default B2
LEVELS = [(11000, 86), (50000, 214), (250000, 430), (1000000, 910),
          (3000000, 2351), (11000000, 4482), (43000000, 7553)]
CHUNK = 25
NICE = ["nice", "-n", "19"]

def gp(expr):
    return subprocess.run(NICE + ["gp", "-q"], input=expr + "\n", capture_output=True, text=True, check=True).stdout

def isprp(n):
    return gp(f"print(ispseudoprime({n}))").strip() == "1"

def run(name, N):
    log = open(f"{W}/ecm_{name}.log", "a", buffering=1)
    lock = threading.Lock()
    st = {"input": N, "small": {}, "primes": [], "composites": [], "levels_done": [], "status": "running", "level": None}
    def save():
        json.dump({k: v for k, v in st.items() if k != "_stop"}, open(f"{W}/state_{name}.json", "w"), indent=1)
    def L(s):
        log.write(f"[{time.strftime('%F %T', time.gmtime())}Z] {s}\n")
    # trial division to 1e7
    out = gp(f"m=factor({N},10^7);for(i=1,#m~,print(m[i,1],\" \",m[i,2]))")
    rest = []
    for line in out.split("\n"):
        if line:
            f, e = map(int, line.split())
            if f <= 10**7:
                st["small"][str(f)] = e
            else:
                rest.append(f)  # entries above 1e7 are not trial-divided
    L(f"trial division to 1e7: {st['small']}; remaining pieces: {[len(str(r)) for r in rest]} digits")
    def place(c):
        (st["primes"] if isprp(c) else st["composites"]).append(c)
    for c in rest:
        place(c)
    st["composites"].sort(); save()
    def chunk(c, b1, n):
        if st.get("_stop"):
            return None
        r = subprocess.run(NICE + ["ecm", "-one", "-c", str(n), str(b1)], input=f"{c}\n", capture_output=True, text=True)
        with lock:
            log.write(r.stdout)
        m = re.search(r"Factor found in step \d: (\d+)", r.stdout)
        if m:
            st["_stop"] = True
        return int(m.group(1)) if m else None
    while st["composites"]:
        c = st["composites"][0]
        found = None; st["_stop"] = False
        for b1, curves in LEVELS:
            st["level"] = {"cofactor_bits": c.bit_length(), "B1": b1, "curves": curves}; save()
            L(f"level B1={b1} curves={curves} on composite of {c.bit_length()} bits")
            chunks = [min(CHUNK, curves - i) for i in range(0, curves, CHUNK)]
            with ThreadPoolExecutor(2) as ex:
                for f in ex.map(lambda n: chunk(c, b1, n), chunks):
                    found = found or f
            if found:
                break
            st["levels_done"].append({"composite_bits": c.bit_length(), "B1": b1, "curves": curves}); save()
        if not found:
            st["status"] = "ECM levels exhausted"; break
        L(f"factor found: {found}")
        st["composites"].remove(c)
        for piece in (found, c // found):
            place(piece)
        st["composites"].sort(); save()
    else:
        st["status"] = "all pieces probable primes"
    st["level"] = None; save(); L(f"end: {st['status']}")

ths = [threading.Thread(target=run, args=(k, v)) for k, v in NUMS.items()]
for t in ths: t.start()
for t in ths: t.join()
