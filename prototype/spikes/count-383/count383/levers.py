"""Size levers and two more hash designs at 383 bits (Task 6). Run: python3 -m count383.levers

Extends D1's size model (count383/size.py, spec Appendix A) without changing it:
size_x() is size() with two extra inputs, the constraint degree `deg` of the row
form and the grinding bits `grind`; at deg = 3 and grind = 0 it equals size()
exactly (tested). Spec = docs/superpowers/specs/2026-12-09-d1-protocol-spec.md.

1. Constraint degree (lever b). Where it enters D1's size: only through tau'.
   - The row form (C) of spec 2.6 is aS^3 + aQ*bQ - e = 0. With degree d it is
     aS^d + aQ*bQ - e = 0.
   - Sum-check (spec 3.7): g = eq * hpoly has degree d + 1 per variable, so each
     of the ell rounds sends d + 1 values (4 at d = 3): (d + 1)*ell elements.
   - Claims: m_S, m_A, m_B, m_E (4), plus the masked intermediates of the
     multiplication constraints (M1)-(M3) of 3.7 step 5. These are products
     psi1*psi2 = psi3 of affine forms (Theorem 2), so aS~(r)^d needs a chain of
     products: an addition chain for d of length L(d). Its last step is the
     final check (M3), so L(d) - 1 intermediates are sent, plus pq = aQ*bQ.
     m_mult = L(d) + 1 (the chain plus (M2)).
   - Linearization (3.8): tau' = tau + m_mult + 1 (PAPER p.24 rule).
     tau'(ell, d) = (d + 1)*ell + 4 + (L(d) - 1) + 1 + (L(d) + 1) + 1
                  = (d + 1)*ell + 2*L(d) + 6.
     d = 3: L = 2, tau' = 4*ell + 10 (66 at ell = 14, spec 1.2). d = 7: L = 4
     (chain 1, 2, 3, 6, 7), m_mult = 5, tau' = 8*ell + 14.
   - Nothing else in (S) depends on d: dP = s + s' - 1 and dQ = 2s + s' - 1 come
     from the DECS and the LCS (spec 1.2), which see only linear constraints on
     the committed vector. The soundness terms that do depend on d (6.1 rows 3
     and 5: (d + 1)/|K| and 2*m_mult/|K|) are about 2^-379 here, far below
     2^-128, and the conditions of 1.4 (characteristic > d + 1, m_mult <=
     sqrt|K|/2) hold at 383 bits.
   - Label: the sum-check degree follows the paper's S-box protocol (degree
     d + 1 per variable, spec 3.7 citing p.68); the split into products
     generalises D1's own (OURS) step 5. So sizes at d = 7 are "computed from
     the generalised tau'", the generalisation itself "argued".

2. Grinding (lever a). A nonce found by the prover, with g leading zero bits of
   the transcript hash, is absorbed just before CHAL OPEN (spec 4.2 step 13).
   Each attempt to re-derive E then costs 2^g hashes, so under the heuristic
   Fiat-Shamir shape of spec 6.4 (q * per-round term) the E term may be
   2^-(lambda - g): rule R1 runs at lambda - g. Nothing else is relaxed: the
   nonce does not make Gamma (6.1 row 1, rule R2), the zero-check, sum-check,
   r_lin or gamma_lcs challenges any dearer to re-derive, and eps_H, eps_zk,
   the digest length D and the tape length T are not per-round terms. R2, D and
   T stay at lambda. Label "argued": spec 6.4 says D1 uses no grinding and no
   figure depends on a work factor; with grinding, row 7 is 2^-(lambda - g) per
   round and meets lambda bits only as a work factor. D3b's design rejected
   grinding for exactly that reason (not like for like with D1's per-round
   definition), so rows with g > 0 are not "128 bits as D3b defines it";
   reconsidering that is the owner's decision. Under spec 6.5's quantum rule
   of thumb Grover cuts the grinding to about g/2 bits, so the quantum rating
   falls below 64 bits for g > 0. Standard practice: STARK provers grind a
   proof-of-work nonce before sampling their query positions to cut the number
   of queries. The nonce is sent: NONCE_BYTES = 8 bytes are added to every
   size with g > 0.

3. Statement costs per call (rows = cells; each row adds exactly one witness
   cell). k(alpha, d) below is the row count of one S-box x^alpha.
   - Poseidon: (t*R_F + R_P) * k, as stmt.py.
   - Rescue-Prime (designers' reference, Marvellous rescue_prime.sage at
     b265d9a98d85, rescue_XLIX_permutation): R rounds, each t forward S-boxes
     x^alpha, MDS, constants, t inverse S-boxes x^(1/alpha), MDS, constants.
     Inverse S-box: witness y = x^(1/alpha), constrain y^alpha = x, where x is
     affine in existing cells (MDS of the forward outputs plus constants).
       alpha 3: one row aS = y, e = x: y^3 - x = 0. 1 row, 1 cell (y).
       alpha 5: y3 = y^3 (cube row), y4 = y3*y, and the final row y4*y - x = 0
                (aQ = y4, bQ = y, e = x). 3 rows, 3 cells (y, y3, y4).
       alpha 7: y3 = y^3, y4 = y3*y, final y4*y3 - x = 0. 3 rows, 3 cells.
     The final product row needs no new cell: its e is the existing affine
     form x. So an inverse S-box costs exactly what a forward one does (the
     forward one's new cell is its output; the inverse one's is y), and a
     round costs 2*t*k. Per call: 2 * t * R * k.
   - Anemoi (designers' reference, anemoi-hash anemoi.sage at 3e86ff0cafa5,
     evaluate_sbox and verification_polynomials): t = 2l, R rounds, each:
     constants, linear layer (free), then l open Flystels on pairs (x, y):
         x <- x - beta*y^2;  y <- y - x^(1/alpha);  x <- x + beta*y^2 + delta,
     output (u, v). The reference verifies each Flystel with two equations,
     w = y - v:
         (a)  w^alpha + beta*y^2 - x = 0
         (b)  w^alpha + beta*v^2 + delta - u = 0.
     v = y - w is affine, so only w and u are new cells.
       alpha 3 (degree 3): (a) aS = w, aQ = beta*y, bQ = y, e = x.
           (b) aS = w, aQ = beta*v, bQ = v, e = u - delta. 2 rows, 2 cells
           (w, u). Minimal: two independent nonlinear relations need two rows.
       alpha 5, 7 (degree 3): w3 = w^3, w4 = w3*w, W = w4*w (alpha 5) or
           w4*w3 (alpha 7), then (a) aQ = beta*y, bQ = y, e = x - W and (b)
           aQ = beta*v, bQ = v, e = u - W - delta. 5 rows, 5 cells (w, w3, w4,
           W, u). Lower bound 4 (argued by a case check): with one cube and
           one product per row, the relations two rows can express do not
           include w^alpha = (affine) for alpha 5 or 7 (cubing a cell brings
           terms of degree 6 or 9 that the single product cannot cancel), so
           (a) needs three rows and (b) one more (it defines u). 5 is not
           shown minimal, so these per-call costs and sizes are upper bounds.
       alpha 7 (degree 7): (a) aS = w, aQ = beta*y, bQ = y, e = x; (b) aS = w,
           aQ = beta*v, bQ = v, e = u - delta. 2 rows, 2 cells.
     The cost depends only on Q being quadratic and E a power map, not on the
     constants beta, delta. Per call: R * l * (Flystel rows).
   - Constants: e = Em*w and aQ = AQ*w carry no constant vector (spec 2.6), but
     Rescue-Prime's inverse rows and Anemoi's rows need constants there. One
     global witness cell fixed to 1 by a direct linear constraint (spec 2.7
     kind) carries them: +1 cell per statement, +1 LCS constraint (m_lcs does
     not enter the size). Poseidon needs none (its constants sit in cAS).
   - Degree 7 applies to alpha = 7 only: aS^7 makes x^7 one row, but no single
     row of that form makes x^3 or x^5.
"""
from math import ceil

from count383.report import SHAPE_383
from count383.size import (P383, Q383, Field, Stmt, _ell, amt_expected, amt_worst, eta_decs,
                           s_prime)
from count383.stmt import ROUND_COUNTS, ROUNDS, overhead

FIELDS = {"p": P383, "q": Q383}
MUL_NS = 37  # ns per 383-bit multiplication, measured (design note section 11, via DOMAIN.md)
NONCE_BYTES = 8  # the grinding nonce, sent when grind > 0


# ---------------------------------------------------------------- degree

def addition_chain_length(d):
    """Shortest addition chain for d (exact, by iterative deepening over all chains)."""
    if d == 1:
        return 0

    def grow(chain, depth):
        if chain[-1] == d:
            return True
        if depth == 0 or chain[-1] << depth < d:
            return False
        sums = sorted({a + b for a in chain for b in chain if chain[-1] < a + b <= d}, reverse=True)
        return any(grow(chain + [x], depth - 1) for x in sums)

    k = 1
    while not grow([1], k):
        k += 1
    return k


def mmult_for(d):
    return addition_chain_length(d) + 1


def taup_for(ell, d):
    """tau'(ell, d) = (d + 1)*ell + 2*L(d) + 6; 4*ell + 10 at d = 3 (module docstring, item 1)."""
    return (d + 1) * ell + 2 * addition_chain_length(d) + 6


# ---------------------------------------------------------------- size, extended

def size_x(lam, N, s, f, st, deg=3, grind=0, worst=True, cap=None, digest=None, tape=None):
    """size() of size.py with constraint degree `deg` (tau' and st.mmult) and `grind` bits
    taken off rule R1 only (plus the 8-byte nonce when grind > 0). R2, D, T stay at lam.
    Exact integers in R1 and R2. `digest` and `tape` (bytes) override D = lam // 4 and
    T = ceil(lam / 8); see TARGETS."""
    if st.mmult != mmult_for(deg):
        raise ValueError("st.mmult must be mmult_for(deg)")
    if not 0 <= grind < lam:
        raise ValueError("grind out of range")
    D, T, w = digest or lam // 4, tape or ceil(lam / 8), f.word_bytes
    taup = taup_for(_ell(st), deg)
    n = ceil((st.omega + taup * f.eta) / s)

    def fx(sp, ed):
        return (2 * D + w * f.eta * (taup + 2 * s + sp) + w * sp * (n + 2 * f.eta + ed)
                + w * s * ed + sp * T)

    if cap is not None and fx(1, 1) > cap:
        return None
    sp = s_prime(lam - grind, N, s)
    if sp is None or s > N - sp:
        return None
    if f.q_domain_cap is not None and 2 * s + sp > f.q_domain_cap:
        return None
    if cap is not None and fx(sp, 1) > cap:
        return None
    ed = eta_decs(lam, N, s, sp, f.p)
    fixed = fx(sp, ed) + (NONCE_BYTES if grind else 0)
    h = N.bit_length() - 1
    return dict(s=s, sp=sp, eta_decs=ed, n=n, taup=taup, fixed=fixed,
                expected=fixed + D * amt_expected(N, sp),
                worst=fixed + D * amt_worst(h, sp) if worst else None,
                amt=(amt_expected(N, sp), amt_worst(h, sp) if worst else None))


def best_x(lam, N, f, st, s_max=None, deg=3, grind=0, digest=None, tape=None):
    """best() of size.py over s = 1..s_max (default N // 2, the "free" option), extended.

    Early stop (exact): every size at s is at least
    LB(s) = 2D + w*eta*(tau' + 2s + 1) + w*s + T (fx(1, 1) without its n term),
    which increases with s; once LB(s) exceeds the best found, no larger s can win.
    """
    s_max = N // 2 if s_max is None else s_max
    D, T, w = digest or lam // 4, tape or ceil(lam / 8), f.word_bytes
    taup = taup_for(_ell(st), deg)
    top = None
    for s in range(1, s_max + 1):
        if top is not None and 2 * D + w * f.eta * (taup + 2 * s + 1) + w * s + T > top["expected"]:
            break
        r = size_x(lam, N, s, f, st, deg, grind, worst=False, cap=top and top["expected"],
                   digest=digest, tape=tape)
        if r and (top is None or r["expected"] < top["expected"]):
            top = r
    if top is None:
        raise ValueError(f"no feasible s in 1..{s_max} at lam={lam}, N={N}")
    return size_x(lam, N, top["s"], f, st, deg, grind, digest=digest, tape=tape)


# ---------------------------------------------------------------- statements

SBOX_ROWS = {(3, 3): 1, (5, 3): 3, (7, 3): 3, (7, 7): 1}       # one S-box x^alpha (or its inverse)
FLYSTEL_ROWS = {(3, 3): 2, (5, 3): 5, (7, 3): 5, (7, 7): 2}    # one Anemoi Flystel
CONST_CELL = {"poseidon": 0, "rescue-prime": 1, "anemoi": 1}   # the global "1" cell


def rounds(family, t, alpha, lam):
    if family == "poseidon":
        return ROUNDS[(family, t, alpha, lam)]
    return ROUND_COUNTS[(family, t, alpha, lam)]


def per_call(family, t, alpha, lam=128, deg=3):
    """Rows (= cells) per permutation call; derivations in the module docstring, item 3."""
    if family == "poseidon":
        perm = rounds(family, t, alpha, lam)
        return (perm.t * perm.rf + perm.rp) * SBOX_ROWS[(alpha, deg)]
    R = rounds(family, t, alpha, lam)
    if family == "rescue-prime":
        return 2 * t * R * SBOX_ROWS[(alpha, deg)]
    if family == "anemoi":
        return R * (t // 2) * FLYSTEL_ROWS[(alpha, deg)]
    raise KeyError(family)


def stmt_x(family, t, alpha, calls, lam=128, deg=3, shape=SHAPE_383):
    rows, cells = overhead(**shape)
    pc = per_call(family, t, alpha, lam, deg)
    return Stmt(rows + calls * pc, cells + calls * pc + CONST_CELL[family], mmult_for(deg))


def field_for(fld):
    return Field(FIELDS[fld], 1, 48, None)


def hash_combos(lam, families=("poseidon", "rescue-prime", "anemoi")):
    """(family, field, t, alpha) with round numbers at lam; x^7 over p and q, x^3, x^5 over q."""
    seen = []
    for (fam, t, alpha, l) in list(ROUNDS) + list(ROUND_COUNTS):
        if l == lam and fam in families:
            for fld in ("p", "q") if alpha == 7 else ("q",):
                if (fam, fld, t, alpha) not in seen:
                    seen.append((fam, fld, t, alpha))
    return seen


def run(fam, fld, t, alpha, N, calls, lam=128, deg=3, grind=0, shape=SHAPE_383, digest=None,
        tape=None, round_lam=None):
    """round_lam: the security level whose round numbers the hash uses (default lam)."""
    rl = round_lam or lam
    st = stmt_x(fam, t, alpha, calls, rl, deg, shape)
    r = best_x(lam, N, field_for(fld), st, deg=deg, grind=grind, digest=digest, tape=tape)
    return dict(family=fam, field=fld, t=t, alpha=alpha, N=N, calls=calls, lam=lam, deg=deg,
                grind=grind, per_call=per_call(fam, t, alpha, rl, deg), rows=st.rows,
                omega=st.omega, s=r["s"], sp=r["sp"], eta_decs=r["eta_decs"], n=r["n"],
                taup=r["taup"], bytes_expected=r["expected"], bytes_worst=r["worst"])


# ---------------------------------------------------------------- targets

# name -> (lam: soundness bits for R1 and R2, digest bytes, tape bytes, round_lam: the security
# level of the permutation's round numbers). Parameter sets of
# QUANTUM.md, next to NOTES.md (computed there; the choice of each is argued):
# "common" keeps today's rounds (8, 46); "strict" uses the designers' M = 256 rounds (8, 95).
TARGETS = {
    "classical-128": (128, 32, 16, 128),
    "classical-192": (192, 48, 24, 192),
    "quantum-128-common": (256, 32, 32, 128),
    "quantum-128-strict": (256, 48, 32, 256),
}


def run_target(target, fam, fld, t, alpha, N, calls, deg=3, shape=SHAPE_383):
    """run() at a named TARGETS entry."""
    lam, D, T, rl = TARGETS[target]
    return run(fam, fld, t, alpha, N, calls, lam, deg, shape=shape, digest=D, tape=T, round_lam=rl)


# ---------------------------------------------------------------- tables

NS = (1024, 4096, 16384, 65536)
BIG_NS = (2**18, 2**20, 2**22)


def hash_table(lam=128, Ns=NS, calls=(80, 86)):
    """Rescue-Prime and Anemoi at degree 3, no grinding (computed)."""
    return [run(fam, fld, t, a, N, c, lam) for fam, fld, t, a in hash_combos(lam, ("rescue-prime", "anemoi"))
            for N in Ns for c in calls]


def grinding_table(gs=(0, 16, 24, 32), N=65536, calls=(80, 86), lam=128):
    """Suite 1 (Poseidon t = 4, x^7, p) with grinding g (argued rule; sizes computed from it)."""
    return [run("poseidon", "p", 4, 7, N, c, lam, grind=g) for g in gs for c in calls]


def degree_table(N=65536, calls=(80, 86), lam=128):
    """Every x^7 hash over p at degree 3 and degree 7."""
    return [run(fam, "p", t, 7, N, c, lam, deg=d)
            for fam, fld, t, a in hash_combos(lam) if fld == "p" for d in (3, 7) for c in calls]


def prover_work(r, N):
    """Estimated work to evaluate the committed polynomials on N points (spec 9's count:
    n_tot + eta_decs polynomials of degree dP = s + s' - 1; eta = 1, so n_tot = n + 2).
    Forward differences: setup about (dP + 1)^2 multiplications per polynomial (its values
    at dP + 1 points by Horner), then N*dP additions. Horner: N*dP multiplications."""
    polys = r["n"] + 2 + r["eta_decs"]
    d = r["s"] + r["sp"] - 1
    return dict(polys=polys, dP=d, fd_additions=polys * N * d, fd_setup_mults=polys * (d + 1) ** 2,
                horner_mults=polys * N * d, horner_seconds=polys * N * d * MUL_NS / 1e9,
                eval_bytes=polys * N * 48)


def large_n_table(Ns=NS + BIG_NS, calls=80, lam=128):
    """Suite 1 at larger N with the estimated prover work."""
    out = []
    for N in Ns:
        r = run("poseidon", "p", 4, 7, N, calls, lam)
        r.update(prover_work(r, N))
        out.append(r)
    return out


def combined(calls, lam=128, gs=(0, 16, 24, 32), Ns=NS + BIG_NS):
    """Every hash x field x degree x grinding x N at lam; sorted by expected bytes."""
    out = []
    for fam, fld, t, a in hash_combos(lam):
        for d in (3, 7) if a == 7 else (3,):
            for g in gs:
                for N in Ns:
                    out.append(run(fam, fld, t, a, N, calls, lam, d, g))
    return sorted(out, key=lambda r: r["bytes_expected"])


RESTRICTIONS = (
    ("every lever", {}),
    ("N <= 65,536", {"N": lambda n: n <= 65536}),
    ("no grinding", {"grind": 0}),
    ("no grinding, N <= 65,536", {"grind": 0, "N": lambda n: n <= 65536}),
    ("degree 3 (any grinding)", {"deg": 3}),
    ("degree 3, no grinding (D1's model only)", {"deg": 3, "grind": 0}),
    ("degree 3, no grinding, N <= 65,536", {"deg": 3, "grind": 0, "N": lambda n: n <= 65536}),
)


def best_under(rows, **conds):
    """First row of `rows` (sorted by size) meeting every condition (a value or a predicate)."""
    ok = lambda r: all(v(r[k]) if callable(v) else r[k] == v for k, v in conds.items())
    return next((r for r in rows if ok(r)), None)


def summary(calls, lam=128):
    """Best combination per field under each restriction of RESTRICTIONS, with prover work."""
    rs = combined(calls, lam)
    out = []
    for fld in ("p", "q"):
        for name, conds in RESTRICTIONS:
            r = dict(best_under(rs, field=fld, **conds), restriction=name)
            r.update(prover_work(r, r["N"]))
            out.append(r)
    return out


def matrix(calls, lam=128, Ns=(65536, 2**22), gs=(0, 32)):
    """Every x^7 hash over p: degree 3 or 7, grinding 0 or 32, N = 65,536 or 2^22."""
    return [run(fam, "p", t, 7, N, calls, lam, d, g)
            for fam, fld, t, a in hash_combos(lam) if fld == "p"
            for d in (3, 7) for g in gs for N in Ns]


def side_by_side_lower_bound(N, calls, lam=128):
    """Option 4 (Poseidon t = 4 and Rescue-Prime t = 4, x^7, over p) with the same calls and
    shape as option 1: a lower bound, since 96-byte digests need a wider shape and more calls."""
    rows, cells = overhead(**SHAPE_383)
    pc = per_call("poseidon", 4, 7, lam) + per_call("rescue-prime", 4, 7, lam)
    st = Stmt(rows + calls * pc, cells + calls * pc + 1, 3)
    r = best_x(lam, N, field_for("p"), st)
    return dict(N=N, calls=calls, per_call=pc, rows=st.rows, s=r["s"], sp=r["sp"],
                bytes_expected=r["expected"], bytes_worst=r["worst"])


def _md(rows, keys):
    lines = ["| " + " | ".join(keys) + " |", "|" + "---|" * len(keys)]
    for r in rows:
        lines.append("| " + " | ".join(f"{r[k]:,.0f}" if isinstance(r[k], float) else
                                       (f"{r[k]:,}" if isinstance(r[k], int) and not isinstance(r[k], bool)
                                        and r[k] >= 10000 else str(r[k])) for k in keys) + " |")
    return "\n".join(lines)


if __name__ == "__main__":
    k = ["family", "field", "t", "alpha", "N", "calls", "per_call", "rows", "s", "sp", "eta_decs",
         "n", "bytes_expected", "bytes_worst"]
    for lam in (128, 192):
        print(f"\n### hashes, degree 3, lambda {lam}\n")
        print(_md(hash_table(lam), k))
    print("\n### grinding, suite 1, N = 65,536\n")
    print(_md(grinding_table(), ["grind", "calls", "s", "sp", "eta_decs", "n", "bytes_expected",
                                 "bytes_worst"]))
    print("\n### degree 7, x^7 over p, N = 65,536\n")
    print(_md(degree_table(), ["family", "t", "deg", "calls", "per_call", "rows", "taup", "s", "sp",
                               "n", "bytes_expected", "bytes_worst"]))
    print("\n### larger N, suite 1, 80 calls\n")
    print(_md(large_n_table(), ["N", "s", "sp", "n", "bytes_expected", "polys", "dP", "fd_additions",
                                "fd_setup_mults", "horner_mults", "horner_seconds", "eval_bytes"]))
    print("\n### option 4 lower bound (80 calls)\n")
    print(_md([side_by_side_lower_bound(N, 80) for N in NS + BIG_NS],
              ["N", "per_call", "rows", "s", "sp", "bytes_expected", "bytes_worst"]))
    kk = ["family", "field", "t", "alpha", "deg", "grind", "N", "s", "sp", "bytes_expected",
          "bytes_worst"]
    for c in (80, 86):
        print(f"\n### x^7 over p, {c} calls: degree x grinding x N\n")
        print(_md(matrix(c), ["family", "t", "deg", "grind", "N", "s", "sp", "n", "bytes_expected",
                              "bytes_worst"]))
        print(f"\n### combined, {c} calls, lambda 128: best per field and restriction\n")
        print(_md(summary(c), ["field", "restriction", "family", "t", "alpha", "deg", "grind", "N", "s",
                               "sp", "bytes_expected", "bytes_worst", "polys", "dP", "fd_additions",
                               "horner_seconds", "eval_bytes"]))
