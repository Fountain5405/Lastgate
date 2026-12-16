"""3-ary hash tree: one level's constraints, a toy row checker, and sizes. Run: python3 -m count383.arity

Row form (D1 spec 2.6): aS^d + aQ*bQ - e = 0 on each row, d = 3 or 7, where aS and bQ
are affine forms (they may carry a constant) and aQ and e are linear forms (no constant).
An affine form here is a dict {cell name: coefficient, ONE: constant}. The checker below
refuses a constant in aQ or e, so the layouts it accepts are valid under that form.

One 3-ary level (ARITY.md section 2), cells t, q, a, b, d0, d2; cur is the node from the
level below (a linear form: rec, or an earlier permutation's output):
    R1  q = t*(t - 1)            aQ = t,       bQ = t - 1,            e = q
    R2  q*(t - 2) = 0            aQ = q,       bQ = t - 2,            e = 0
    R3  d0 = (cur - a)*e0(t)     aQ = cur - a, bQ = q/2 - t + 1,      e = d0
    R4  d2 = (cur - b)*e2(t)     aQ = cur - b, bQ = q/2,              e = d2
    slots: s0 = a + d0,  s1 = cur - d0 - d2,  s2 = b + d2   (affine, no row)
For t = 0, 1, 2 the slots are (cur, a, b), (a, cur, b), (a, b, cur): a and b are the two
siblings in slot order. e0 = (t - 1)(t - 2)/2 and e2 = t(t - 1)/2 are the Lagrange
indicators of t = 0 and t = 2, affine in (t, q).
"""
from count383.levers import TARGETS, run, run_target
from count383.report import SHAPE_383, SHAPE_383_3ARY
from count383.stmt import calls_for

ONE = 1  # key of the constant term in an affine form


def _ev(form, w, p):
    return sum(c * (1 if k == ONE else w[k]) for k, c in form.items()) % p


def _add(*forms):
    out = {}
    for f in forms:
        for k, c in f.items():
            out[k] = out.get(k, 0) + c
    return out


def check_row(row, w, p, deg=3):
    """True iff aS^deg + aQ*bQ - e = 0 mod p at witness w."""
    aS, aQ, bQ, e = row
    if ONE in aQ or ONE in e:
        raise ValueError("aQ and e carry no constant (D1 spec 2.6)")
    return (pow(_ev(aS, w, p), deg, p) + _ev(aQ, w, p) * _ev(bQ, w, p) - _ev(e, w, p)) % p == 0


def names(k):
    return {n: f"{n}{k}" for n in ("t", "q", "a", "b", "d0", "d2", "c")}


def level_rows(k, p, cur=None):
    """The four rows R1-R4 of level k; cur defaults to a toy cell c<k>."""
    n = names(k)
    cur = {n["c"]: 1} if cur is None else cur
    h = pow(2, -1, p)
    return [
        ({}, {n["t"]: 1}, {n["t"]: 1, ONE: -1}, {n["q"]: 1}),
        ({}, {n["q"]: 1}, {n["t"]: 1, ONE: -2}, {}),
        ({}, _add(cur, {n["a"]: -1}), {n["q"]: h, n["t"]: -1, ONE: 1}, {n["d0"]: 1}),
        ({}, _add(cur, {n["b"]: -1}), {n["q"]: h}, {n["d2"]: 1}),
    ]


def slot_forms(k, cur=None):
    n = names(k)
    cur = {n["c"]: 1} if cur is None else cur
    return (_add({n["a"]: 1}, {n["d0"]: 1}),
            _add(cur, {n["d0"]: -1, n["d2"]: -1}),
            _add({n["b"]: 1}, {n["d2"]: 1}))


def honest_level(k, t, cur, a, b, p):
    """Witness of level k: cur sits at slot t, a and b are the siblings in slot order."""
    n = names(k)
    q = t * (t - 1) % p
    h = pow(2, -1, p)
    return {n["t"]: t % p, n["q"]: q, n["a"]: a, n["b"]: b, n["c"]: cur,
            n["d0"]: (cur - a) * (q * h - t + 1) % p, n["d2"]: (cur - b) * q * h % p}


def slots(k, w, p):
    return tuple(_ev(f, w, p) for f in slot_forms(k))


def level_ok(k, w, p, deg=3):
    return all(check_row(r, w, p, deg) for r in level_rows(k, p))


# ---------------------------------------------------------------- index and its bound

def index_form(depth):
    """index = sum 3^k t_k: affine in the trits, so free (no row)."""
    return {names(k)["t"]: 3 ** k for k in range(depth)}


def range_rows(r):
    """Booleanity rows of the index bits beta_j (the bit rows of D1 spec 2.6)."""
    return [({}, {f"beta{j}": 1}, {f"beta{j}": 1, ONE: -1}, {}) for j in range(r)]


def range_linear(depth, r):
    """Direct linear constraint sum 2^j beta_j - sum 3^k t_k = 0 (LCS, not a row)."""
    return _add({f"beta{j}": 1 << j for j in range(r)},
                {k: -c for k, c in index_form(depth).items()})


def linear_ok(form, w, p):
    return _ev(form, w, p) == 0


# Standalone trit validity t(t-1)(t-2) = 0, one row each (not used in the level, where
# R2 does it with q, at either degree):
TRIT_ROW_DEG3 = ({"t": 1}, {"t": 1}, {"t": -3, ONE: 2}, {})    # t^3 + t(2 - 3t)
TRIT_ROW_DEG7 = ({"t": 1}, {"t": 1}, {"t": -63, ONE: 62}, {})  # t^7 + t(62 - 63t)


def count_roots(coeffs, p):
    """Number of distinct roots in F_p of sum coeffs[i] x^i: deg gcd(f, x^p - x)."""
    f = [c % p for c in coeffs]
    while f and f[-1] == 0:
        f.pop()

    def mod(a, m):
        a = a[:]
        inv = pow(m[-1], -1, p)
        while len(a) >= len(m):
            c, sh = a[-1] * inv % p, len(a) - len(m)
            for i, mc in enumerate(m):
                a[sh + i] = (a[sh + i] - c * mc) % p
            while a and a[-1] == 0:
                a.pop()
        return a

    def mul(a, b):
        r = [0] * (len(a) + len(b) - 1) if a and b else []
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
        return r

    r, base, e = [1], [0, 1], p
    while e:
        if e & 1:
            r = mod(mul(r, base), f)
        base, e = mod(mul(base, base), f), e >> 1
    r += [0] * (2 - len(r))
    r[1] = (r[1] - 1) % p
    while r and r[-1] == 0:
        r.pop()
    a, b = f, r
    while b:
        a, b = b, mod(a, b)
    return len(a) - 1


# ---------------------------------------------------------------- sizes

CASES = (("binary, MK", 2, True), ("binary, no MK", 2, False),
         ("3-ary, MK", 3, True), ("3-ary, no MK", 3, False))
HASHES = ("poseidon", "anemoi")  # both t = 4, x^7, over p
# Reviewer's preliminary figures: suite 1, N = 65,536, lambda 128, binary per-level rows.
REVIEWER = {(58, 3): 140240, (58, 7): 81929, (56, 3): 137168, (56, 7): 80489}


def shape_for(arity, range_bits=None):
    return SHAPE_383 if arity == 2 else dict(SHAPE_383_3ARY, range_bits=range_bits)


def size_row(fam, arity, mk, N, lam, deg, range_bits=None):
    c = calls_for(arity, mk)
    r = run(fam, "p", 4, 7, N, c, lam, deg, shape=shape_for(arity, range_bits))
    return dict(r, arity=arity, mk=mk, range_bits=range_bits)


def target_row(fam, arity, mk, N, target, deg):
    """size_row() at a named levers.TARGETS entry (default index bound)."""
    c = calls_for(arity, mk)
    r = run_target(target, fam, "p", 4, 7, N, c, deg, shape=shape_for(arity))
    return dict(r, arity=arity, mk=mk, range_bits=None, target=target)


def target_table(Ns=(65536, 4096), degs=(3, 7), fams=("poseidon",)):
    """Every target x N x degree x case (CASES) for each hash in fams."""
    return [target_row(f, a, mk, N, t, d) for f in fams for t in TARGETS for N in Ns for d in degs
            for _, a, mk in CASES]


def size_table(Ns=(4096, 65536), lams=(128, 192), degs=(3, 7), range_bits=None):
    return [size_row(fam, a, mk, N, lam, d, range_bits) for fam in HASHES for lam in lams
            for N in Ns for d in degs for _, a, mk in CASES]


def reviewer_delta():
    """(calls, deg, reviewer figure, binary-row recomputation, 3-ary computed, delta)."""
    out = []
    for (c, d), fig in REVIEWER.items():
        b = run("poseidon", "p", 4, 7, 65536, c, 128, d)["bytes_expected"]
        t = run("poseidon", "p", 4, 7, 65536, c, 128, d, shape=SHAPE_383_3ARY)["bytes_expected"]
        out.append((c, d, fig, b, t, t - fig))
    return out


if __name__ == "__main__":
    for rb in (None, 32):
        print(f"\n### range_bits = {rb}\n")
        print("| hash | lambda | N | degree | case | calls | rows | omega | s | sp | bytes expected | bytes worst |")
        print("|---|---|---|---|---|---|---|---|---|---|---|---|")
        tab = size_table(range_bits=rb) if rb is None else [
            size_row(f, a, mk, 65536, lam, d, rb) for f in HASHES for lam in (128, 192)
            for d in (3, 7) for _, a, mk in CASES if a == 3]
        for r in tab:
            case = next(n for n, a, m in CASES if a == r["arity"] and m == r["mk"])
            print(f"| {r['family']} | {r['lam']} | {r['N']:,} | {r['deg']} | {case} | {r['calls']} | "
                  f"{r['rows']:,} | {r['omega']:,} | {r['s']} | {r['sp']} | "
                  f"{r['bytes_expected']:,.0f} | {r['bytes_worst']:,} |")
    print("\n### targets (Poseidon; Anemoi at the planned design only)\n")
    print("| hash | target | N | degree | case | calls | rows | s | sp | bytes expected | bytes worst |")
    print("|---|---|---|---|---|---|---|---|---|---|---|")
    for r in target_table() + [target_row("anemoi", 3, False, N, t, d) for t in
                               ("classical-128", "quantum-128-common") for N in (65536, 4096)
                               for d in (3, 7)]:
        case = next(n for n, a, m in CASES if a == r["arity"] and m == r["mk"])
        print(f"| {r['family']} | {r['target']} | {r['N']:,} | {r['deg']} | {case} | {r['calls']} | "
              f"{r['rows']:,} | {r['s']} | {r['sp']} | {r['bytes_expected']:,.0f} | "
              f"{r['bytes_worst']:,} |")
    print("\n### reviewer delta (suite 1, N = 65,536, lambda 128)\n")
    for row in reviewer_delta():
        print(row)
