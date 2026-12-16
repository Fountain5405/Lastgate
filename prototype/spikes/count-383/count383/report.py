"""Results table at 383 bits: Poseidon only, suite 1 first. Run: python3 -m count383.report"""
from count383.size import P383, Q383, Field, best
from count383.stmt import ROUNDS, stmt_for

SHAPE_383 = dict(n_in=2, n_out=2, depth=32, digest_width=1)
SHAPE_383_3ARY = dict(n_in=2, n_out=2, depth=21, digest_width=1, arity=3)  # ARITY.md
# Domain options (DOMAIN.md section 4): (q_domain_cap, s_max as a function of N).
OPTIONS = {"free": (None, lambda N: N // 2), "cap1024": (1024, lambda N: 512)}
FIELDS = {"p": P383, "q": Q383}


def _combos(lam):
    """(field, t, alpha): x^7 runs over p and q, x^3 and x^5 over q only (design note section 8)."""
    for (fam, t, alpha, l), _ in ROUNDS.items():
        if l == lam:
            for fld in ("p", "q") if alpha == 7 else ("q",):
                yield fam, fld, t, alpha


def _row(fam, fld, t, alpha, lam, N, calls, opt):
    cap, smax = OPTIONS[opt]
    perm = ROUNDS[(fam, t, alpha, lam)]
    st = stmt_for(calls, perm, **SHAPE_383)
    sm = smax(N)
    r = best(lam, N, Field(FIELDS[fld], 1, 48, cap), st, sm)
    return dict(family=fam, field=fld, t=t, alpha=alpha, lam=lam, N=N, calls=calls, option=opt,
                bytes_expected=r["expected"], bytes_worst=r["worst"], s=r["s"], sp=r["sp"],
                eta_decs=r["eta_decs"], n=r["n"], rows=st.rows, omega=st.omega,
                s_at_edge=r["s"] == sm)


def table(lams=(128, 192), Ns=(1024, 4096, 16384, 65536), calls=(80, 86)):
    return [_row(fam, fld, t, alpha, lam, N, c, opt)
            for lam in lams for fam, fld, t, alpha in _combos(lam)
            for N in Ns for c in calls for opt in OPTIONS]


def route2_calls(w, h, msg_bits=256):
    """WOTS+ worst case + L-tree + XMSS path: len*(w-1) + (len-1) + h."""
    lg = w.bit_length() - 1
    len1 = -(-msg_bits // lg)
    e = 0
    while w ** (e + 1) <= len1 * (w - 1):  # len2 = floor(log_w(len1*(w-1))) + 1, exact
        e += 1
    n = len1 + e + 1
    return n * (w - 1) + (n - 1) + h


def route2_table(Ns=(1024, 4096, 16384, 65536)):
    """Suite 1 (Poseidon t=4, x^7, 128-bit rounds) over p, free option, lam 128; estimated."""
    perm = ROUNDS[("poseidon", 4, 7, 128)]
    out = []
    for w in (4, 16):
        for h in (10, 20):
            calls = 80 + 2 * route2_calls(w, h)
            st = stmt_for(calls, perm, **SHAPE_383)
            for N in Ns:
                r = best(128, N, Field(P383, 1, 48, None), st, N // 2)
                out.append(dict(w=w, h=h, calls=calls, N=N, rows=st.rows, bytes_expected=r["expected"],
                                bytes_worst=r["worst"], s=r["s"], sp=r["sp"], s_at_edge=r["s"] == N // 2))
    return out


def _md(rows, keys):
    lines = ["| " + " | ".join(keys) + " |", "|" + "---|" * len(keys)]
    for r in rows:
        lines.append("| " + " | ".join(f"{r[k]:,.0f}" if isinstance(r[k], float) else str(r[k])
                                       for k in keys) + " |")
    return "\n".join(lines)


if __name__ == "__main__":
    keys = ["option", "field", "t", "alpha", "N", "calls", "rows", "s", "sp", "eta_decs", "n",
            "bytes_expected", "bytes_worst", "s_at_edge"]
    rows = table()
    for lam in (128, 192):
        print(f"\n### lambda = {lam}\n")
        print(_md([r for r in rows if r["lam"] == lam], keys))
    print("\n### route 2 (suite 1, P383, free, lambda 128)\n")
    print(_md(route2_table(), ["w", "h", "calls", "N", "rows", "s", "sp", "bytes_expected",
                               "bytes_worst", "s_at_edge"]))
