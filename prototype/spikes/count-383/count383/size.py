"""D1 spec Appendix A size script, with every field constant a parameter."""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import ceil, comb, log2

KOALA = 2**31 - 2**24 + 1
P383 = 2**383 - 187
Q383 = 2**383 - 1808448902127852714856929094364657048653495778980745045745


@dataclass(frozen=True)
class Field:
    p: int
    eta: int
    word_bytes: int
    q_domain_cap: int | None  # bound on 2s + s'; None = no cap from a domain


@dataclass(frozen=True)
class Stmt:
    rows: int
    omega: int
    mmult: int


D1_STMT = Stmt(14158, 14750, 3)


def _ell(st):
    return (st.rows - 1).bit_length()  # exact ceil(log2(rows))


def _taup(st):
    return 4 * _ell(st) + 6 + st.mmult + 1


@lru_cache(maxsize=None)
def s_prime(lam, N, s):  # rule R1
    sp, a, b = 1, 2 * s, N  # a = comb(2s+sp-1, sp), b = comb(N, sp), updated exactly
    while 2 * s + sp - 1 < N:
        if a << lam <= b:
            return sp
        a, b, sp = a * (2 * s + sp) // (sp + 1), b * (N - sp) // (sp + 1), sp + 1
    return None


@lru_cache(maxsize=None)
def eta_decs(lam, N, s, sp, p):  # rule R2
    c = comb(N, s + sp + 1) << lam
    e = 1
    while p**e < c:
        e += 1
    return e


@lru_cache(maxsize=None)
def amt_expected(N, sp):
    tot, m = Fraction(0), 1
    while m < N:
        tot += Fraction(N // m * (comb(N - m, sp) - comb(N - 2 * m, sp)), comb(N, sp))
        m *= 2
    return float(tot)


@lru_cache(maxsize=None)
def amt_worst(h, k):
    if h == 0:
        return 0
    half = 1 << (h - 1)
    return max((amt_worst(h - 1, k) + 1) if (a == 0 or a == k)
               else (amt_worst(h - 1, a) + amt_worst(h - 1, k - a))
               for a in range(max(0, k - half), min(k, half) + 1))


def size(lam, N, s, f, st, worst=True, cap=None):
    """cap: give up (None) once a lower bound on the size exceeds it; best() uses this."""
    D, T, w = lam // 4, ceil(lam / 8), f.word_bytes
    taup = _taup(st)
    n = ceil((st.omega + taup * f.eta) / s)

    def fx(sp, ed):
        return (2 * D + w * f.eta * (taup + 2 * s + sp) + w * sp * (n + 2 * f.eta + ed)
                + w * s * ed + sp * T)

    if cap is not None and fx(1, 1) > cap:
        return None
    sp = s_prime(lam, N, s)
    if sp is None or s > N - sp:
        return None
    if f.q_domain_cap is not None and 2 * s + sp > f.q_domain_cap:
        return None
    if cap is not None and fx(sp, 1) > cap:
        return None
    ed = eta_decs(lam, N, s, sp, f.p)
    fixed = fx(sp, ed)
    h = N.bit_length() - 1
    return dict(s=s, sp=sp, eta_decs=ed, n=n, fixed=fixed,
                expected=fixed + D * amt_expected(N, sp),
                worst=fixed + D * amt_worst(h, sp) if worst else None,
                amt=(amt_expected(N, sp), amt_worst(h, sp) if worst else None))


def best(lam, N, f, st, s_max=512):
    top = None
    for s in range(1, s_max + 1):
        r = size(lam, N, s, f, st, worst=False, cap=top and top["expected"])
        if r and (top is None or r["expected"] < top["expected"]):
            top = r
    return size(lam, N, top["s"], f, st)


def bits(lam, N, r, f, st, d: int = 3):
    s, sp = r["s"], r["sp"]
    k = f.eta * log2(f.p)
    return dict(decs=r["eta_decs"] * log2(f.p) - log2(comb(N, s + sp + 1)),
                opening=log2(comb(N, sp)) - log2(comb(2 * s + sp - 1, sp)),
                zero_check=k - log2(_ell(st)), sumcheck_round=k - log2(d + 1),
                linearization=k - log2(2 * st.mmult), lcs_gamma=k)
