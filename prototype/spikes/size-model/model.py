#!/usr/bin/env python3
"""Byte-count model of a purpose-built hash-based proof. A paper estimate.

Nothing here proves or verifies anything. It counts the bytes that a
proof of a given shape would contain, so that design points can be
compared before any prover is written. See NOTES.md for the protocol
shape assumed, and for what the model leaves out.

Usage: python3 -I model.py            (prints all tables)
"""
import itertools
import math

BASE = 4  # bytes per base-field element (a 31-bit prime field)


def ext_bytes(lam, rule, dom_bits):
    """Bytes per extension-field element.

    The field must be large enough that the algebraic error terms stay
    below 2^-lam. Those terms grow with the domain size, and grow faster
    under the proven (Johnson) analysis than under the capacity conjecture.
    This is an allowance, not a derived bound.
    """
    slack = dom_bits if rule == "capacity" else 2 * dom_bits
    return 4 * math.ceil((lam + slack + 10) / 31)


def size(v, r, lam, rule, g, cap, folds, zk=True):
    """Total proof bytes, plus a breakdown.

    v      log2 of the witness length in base-field cells (one column)
    r      log2(1/rate) of the Reed-Solomon code
    lam    target security in bits
    rule   'capacity' (each query counts r bits, conjectured) or
           'johnson'  (each query counts r/2 bits, proven regime)
    g      grinding bits
    cap    Merkle cap height (top levels replaced by 2^cap digests)
    folds  list of fold sizes k_i; oracle i has leaves of 2^k_i elements
    """
    dom = v + r
    h = math.ceil(2 * lam / 8)              # digest bytes: collisions at lam bits
    ext = ext_bytes(lam, rule, dom)
    per_query_bits = r if rule == "capacity" else r / 2
    q = math.ceil((lam - g) / per_query_bits)
    final_bits = v - sum(folds)
    if final_bits < 0:
        return None
    salt = math.ceil(lam / 8) if zk else 0  # per opened leaf, for hiding

    per_q = 0
    depth = dom
    for i, k in enumerate(folds):
        elem = BASE if i == 0 else ext      # first oracle is over the base field
        path = max(depth - k - cap, 0)
        per_q += (2 ** k) * elem + salt + path * h
        depth -= k

    trees = len(folds)
    caps = trees * (2 ** cap) * h
    final = (2 ** final_bits) * ext
    # Three sumchecks of v rounds each: the constraint check (degree 3, three
    # elements a round after dropping one), the matrix check and the opening
    # (degree 2, two elements a round each).
    sumcheck = v * (3 + 2 + 2) * ext
    misc = 8 + (trees + 1) * ext + 4 * ext + (16 * ext if zk else 0)
    fixed = caps + final + sumcheck + misc
    return {
        "total": fixed + q * per_q, "q": q, "per_q": per_q, "fixed": fixed,
        "h": h, "ext": ext, "dom": dom,
    }


def best(v, lam, rule, dom_max, g_max=24):
    """Smallest proof for a witness of 2^v cells within an encoding budget."""
    out = None
    fold_sets = []
    for n in (1, 2, 3, 4):
        fold_sets += [f for f in itertools.product(range(2, 8), repeat=n)]
    for r in range(4, dom_max - v + 1):
        for g in (16, 20, 24, 28, 32):
            if g > g_max:
                continue
            for cap in range(0, 6):
                for folds in fold_sets:
                    s = size(v, r, lam, rule, g, cap, folds)
                    if s is None:
                        continue
                    if out is None or s["total"] < out[0]["total"]:
                        out = (s, r, g, cap, folds)
    return out


def plonky2_cross_check():
    """Apply the same counting to our measured Plonky2 proof.

    Measured (lab job 13): 48,042 bytes uncompressed, 45,342 compressed,
    2^12 rows, rate 2^-11, 7 queries, cap height 3, 32-byte digests.
    Column counts are Plonky2's standard recursion config as recalled:
    86 constants and sigmas, 135 wires, 20 partial products, 16 quotient.
    """
    q, h, cap, dom = 7, 32, 3, 12 + 11
    cols = [86, 135, 20, 16]
    initial = sum(c * 8 + (dom - cap) * h for c in cols)
    rounds, depth = 0, dom
    for k in (4, 4, 4):                     # three folds by 16, final poly 2^0..2^4
        depth -= k
        rounds += 16 * 16 + max(depth - cap, 0) * h
    openings = sum(cols) * 16 + (135 + 20) * 16   # at zeta, and at g*zeta
    return q * (initial + rounds) + openings + 4 * 8 * h, initial, rounds


def main():
    est, initial, rounds = plonky2_cross_check()
    print("Cross-check against the measured Plonky2 proof")
    print(f"  model {est:,} B (per query {initial + rounds:,} B: "
          f"{initial:,} initial + {rounds:,} folding); measured 48,042 B\n")

    print("Smallest modelled proof, zero-knowledge allowance included")
    print("  v = log2(witness cells); budget = log2(encoded size) the wallet must compute")
    hdr = f"  {'v':>3} {'bits':>4} {'rule':>9} {'budget':>6} | {'bytes':>7} {'q':>3} {'r':>3} {'g':>3} {'cap':>3} folds"
    print(hdr)
    for lam in (100, 128):
        for rule in ("capacity", "johnson"):
            for v in (14, 16, 18, 20):
                for dom_max in (24, 26, 28):
                    if dom_max - v < 4:
                        continue
                    s, r, g, cap, folds = best(v, lam, rule, dom_max)
                    print(f"  {v:>3} {lam:>4} {rule:>9} {dom_max:>6} | "
                          f"{s['total']:>7,} {s['q']:>3} {r:>3} {g:>3} {cap:>3} {list(folds)}")
            print()

    print("Effect of more grinding (v=14, 100 bits, capacity, budget 2^26)")
    for g_max in (16, 24, 28, 32):
        s, r, g, cap, folds = best(14, 100, "capacity", 26, g_max)
        print(f"  g<={g_max}: {s['total']:,} B, q={s['q']}, r={r}")


if __name__ == "__main__":
    main()
