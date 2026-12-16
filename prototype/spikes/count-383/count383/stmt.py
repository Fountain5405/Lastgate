"""Arithmetic-hash statement model, pinned to D1 stage A (spec = D1 protocol spec,
docs/superpowers/specs/2026-12-09-d1-protocol-spec.md).

Layout rule (spec section 2, found by heading):
  hash part, per permutation call (2.2 line 259; 2.4 lines 312-316; 2.6 lines 410-412):
    S-boxes = t*rf + rp   (rf full rounds of t S-boxes, rp partial rounds of one).
    Each S-box costs k constraint rows and k new witness cells (its outputs).
  non-hash part, overhead(): amount and index bit rows, selection rows, free
    witness cells (2.4 lines 285-317; 2.6 lines 410-426; 2.9 lines 517-529).
  rows  = overhead rows  + calls * S * k
  omega = overhead cells + calls * S * k
  mmult = 3 (spec lines 91, 840: M1, M2, M3), independent of alpha.
  `calls` counts every hash evaluation in the statement, tree levels included.

Tree arity (2 or 3; ARITY.md). Per input and tree level, with dw = digest_width:
  arity 2: 1 index bit (1 booleanity row, 1 cell), dw siblings (dw cells), dw swap
           differences d = b*(sib - cur) (dw rows, dw cells): 1 + dw rows, 1 + 2*dw cells.
  arity 3: 1 trit t (1 cell), q = t*(t - 1) (1 row, 1 cell), validity q*(t - 2) = 0
           (1 row), 2*dw siblings (2*dw cells), 2*dw placement products
           d0 = (cur - a)*e0(t), d2 = (cur - b)*e2(t) (2*dw rows, 2*dw cells):
           2 + 2*dw rows, 2 + 4*dw cells. Same count at degree 3 and degree 7.
  The index is the affine recomposition of the path digits (free); its bound is the
  tree size arity**depth. range_bits = r adds an r-bit decomposition of the index
  (r booleanity rows and r cells per input; one direct linear constraint, which does
  not enter the size) so that index < 2**r as well.

S-box chains under the row form aS^3 + aQ*bQ - e = 0 (spec 2.6 line 408), one
new witness cell per row. The cube is a single row (aS^3 - e = 0), so:
  alpha 3: x3 = x^3                          -> 1 row, 1 cell (stage A)
  alpha 5: x3 = x^3, x4 = x3*x, x5 = x4*x     -> 3 rows, 3 cells
  alpha 7: x3 = x^3, x4 = x3*x, x7 = x4*x3    -> 3 rows, 3 cells
The brief's 4-product chain (x2, x3, x4, x7) is superseded: the spec's row
admits a cube, which saves one row and cell. x^7 is not x^3.
"""
from dataclasses import dataclass

from count383.size import Stmt


@dataclass(frozen=True)
class Perm:
    t: int
    rf: int
    rp: int
    alpha: int


_K = {3: 1, 5: 3, 7: 3}  # rows (= cells) per S-box, by alpha

STAGE_A_PERM = Perm(16, 8, 20, 3)  # spec 2.2: width 16, 4+4 external, 20 internal, x^3
STAGE_A_CALLS = 90  # spec 2.3 line 280


LEAVES = 2**32       # leaf count the tree must cover (D3b's 32-level tree)
OTHER_CALLS = 16     # 80 - 2*32: 8 shared, 4 nullifier, 2 amounts, 2 ownership (MK)
MK_CALLS = 2         # mk = Hs(MK, s), one call per input


def levels(arity, leaves=LEAVES):
    """Tree depth: the least d with arity**d >= leaves (32 for arity 2, 21 for arity 3)."""
    d = 0
    while arity ** d < leaves:
        d += 1
    return d


def calls_for(arity, mk=True, n_in=2, leaves=LEAVES):
    """Permutation calls: n_in tree paths plus the rest; 80 / 78 (arity 2) and 58 / 56
    (arity 3) with / without MK."""
    return n_in * levels(arity, leaves) + OTHER_CALLS - (0 if mk else MK_CALLS)


def level_cost(arity, digest_width):
    """(rows, cells) per input and tree level; module docstring, 'Tree arity'."""
    if arity == 2:
        return 1 + digest_width, 1 + 2 * digest_width
    if arity == 3:
        return 2 + 2 * digest_width, 2 + 4 * digest_width
    raise ValueError("arity must be 2 or 3")


def overhead(n_in, n_out, depth, digest_width, arity=2, range_bits=None):
    """(rows, cells) of the non-hash part; (838, 1430) at (2, 2, 32, 8).

    Digest-sized items scale with digest_width: s, r, rho (inputs), ok, rho
    (outputs), siblings and swap differences (2.4 lines 292-300, 302-308) and
    selection rows (2.6 line 414). Amount bits (64 per record), index bits
    (depth per input) and the 6 carry bits are kept at stage A's count: the
    spec does not state their dependence on the field or the digest width.
    arity 3 replaces each level's bit and swap rows by level_cost(3, .);
    range_bits adds an index bit decomposition per input (ARITY.md).
    """
    lr, lc = level_cost(arity, digest_width)
    rb = range_bits or 0
    rows = 64 * (n_in + n_out) + 6 + n_in * (depth * lr + rb)
    cells = (n_in * (3 * digest_width + 64 + depth * lc + rb)
             + n_out * (2 * digest_width + 64) + 6)
    return rows, cells


def stmt_for(calls, perm, n_in=2, n_out=2, depth=32, digest_width=8, arity=2, range_bits=None):
    k = _K[perm.alpha]
    per_call = (perm.t * perm.rf + perm.rp) * k
    rows, cells = overhead(n_in, n_out, depth, digest_width, arity, range_bits)
    return Stmt(rows + calls * per_call, cells + calls * per_call, 3)


# Poseidon: full permutations (t, rf = R_F, rp = R_P, alpha). Design note
# 2026-12-11-jamtis-two-proofs-design.md section 8, "Round numbers at 128 bits"
# and the line after it for 192 bits. Keyed (family, t, alpha, security bits);
# the two security levels are separate entries.
ROUNDS = {
    ("poseidon", 3, 7, 128): Perm(3, 8, 46, 7),
    ("poseidon", 4, 7, 128): Perm(4, 8, 46, 7),
    ("poseidon", 3, 5, 128): Perm(3, 8, 56, 5),
    ("poseidon", 4, 5, 128): Perm(4, 8, 56, 5),
    ("poseidon", 3, 3, 128): Perm(3, 8, 83, 3),
    ("poseidon", 4, 3, 128): Perm(4, 8, 84, 3),
    ("poseidon", 3, 7, 192): Perm(3, 8, 70, 7),
    ("poseidon", 4, 7, 192): Perm(4, 8, 70, 7),
    ("poseidon", 4, 7, 256): Perm(4, 8, 95, 7),  # designers' script at M = 256 (quantum-128 "strict")
}

# Rescue-Prime and Anemoi: round counts only, not full permutations. Not sized
# in this spike. Same key shape as ROUNDS. Anemoi has width 4 only.
ROUND_COUNTS = {
    ("rescue-prime", 3, 7, 128): 12, ("rescue-prime", 4, 7, 128): 9,
    ("rescue-prime", 3, 5, 128): 14, ("rescue-prime", 4, 5, 128): 11,
    ("rescue-prime", 3, 3, 128): 18, ("rescue-prime", 4, 3, 128): 14,
    ("anemoi", 4, 7, 128): 13, ("anemoi", 4, 5, 128): 14,
    ("anemoi", 4, 3, 128): 14,
    ("rescue-prime", 3, 7, 192): 17, ("rescue-prime", 4, 7, 192): 14,
    ("anemoi", 4, 7, 192): 17,
}
