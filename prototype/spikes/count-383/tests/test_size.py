import math
import unittest

from count383.size import D1_STMT, KOALA, P383, Field, Stmt, best, bits, size

# D1 spec section 5.5 "Predicted sizes" table (lines 1182-1191):
# (lam, N) -> (s, s', eta_decs, n, bytes expected, bytes worst).
# The table prints whole bytes, so the script's floats are compared rounded.
D1_TABLE = {
    (128, 1024): (67, 48, 21, 226, 66387, 67420),
    (128, 4096): (61, 26, 24, 248, 45320, 45960),
    (128, 16384): (54, 18, 26, 280, 37736, 38192),
    (128, 65536): (53, 14, 29, 285, 33387, 33740),
    (100, 1024): (68, 37, 19, 221, 49944, 50602),
    (100, 4096): (70, 21, 24, 215, 34979, 35373),
    (100, 16384): (54, 14, 24, 279, 29116, 29390),
    (100, 65536): (55, 11, 28, 273, 26163, 26366),
}
# Breakdown table (section 5.5, lines 1195-1205): fixed part at N = 4096.
D1_FIXED_4096 = {128: 39944, 100: 31423}


class TestSize(unittest.TestCase):
    def test_d1_known_answers(self):
        for (lam, N), exp in D1_TABLE.items():
            f = Field(KOALA, {128: 5, 100: 4}[lam], 4, 1024)
            r = best(lam, N, f, D1_STMT)
            self.assertEqual((r["s"], r["sp"], r["eta_decs"], r["n"]), exp[:4])
            self.assertEqual(round(r["expected"]), exp[4])
            self.assertEqual(round(r["worst"]), exp[5])
            if N == 4096:
                self.assertEqual(r["fixed"], D1_FIXED_4096[lam])

    def test_rules_exact_at_383(self):
        f = Field(P383, 1, 48, None)
        r = size(128, 4096, 64, f, D1_STMT)
        # Appendix A rule R2: least e >= 1 with P**e >= comb(N, s+sp+1) << lam.
        c = math.comb(4096, 64 + r["sp"] + 1) << 128
        self.assertTrue(P383 ** r["eta_decs"] >= c > P383 ** (r["eta_decs"] - 1))
        # Appendix A rule R1: least sp with comb(2s+sp-1, sp) << lam <= comb(N, sp).
        sp = r["sp"]
        self.assertLessEqual(math.comb(2 * 64 + sp - 1, sp) << 128, math.comb(4096, sp))
        for j in range(1, sp):
            self.assertGreater(math.comb(2 * 64 + j - 1, j) << 128, math.comb(4096, j))

    def test_word_bytes_scale(self):
        a = size(128, 4096, 64, Field(P383, 1, 4, None), D1_STMT)
        b = size(128, 4096, 64, Field(P383, 1, 48, None), D1_STMT)
        self.assertGreater(b["fixed"], 10 * a["fixed"] // 2)

    def test_q_domain_cap_is_parameter(self):
        capped = size(128, 65536, 512, Field(P383, 1, 48, 1024), D1_STMT)
        free = size(128, 65536, 512, Field(P383, 1, 48, None), D1_STMT)
        self.assertIsNone(capped)
        self.assertIsNotNone(free)

    def test_bits_sumcheck_round_degree_aware(self):
        f = Field(P383, 1, 48, None)
        r = best(128, 4096, f, D1_STMT)
        b3, b7 = bits(128, 4096, r, f, D1_STMT), bits(128, 4096, r, f, D1_STMT, d=7)
        self.assertEqual(bits(128, 4096, r, f, D1_STMT, d=3), b3)
        self.assertAlmostEqual(b3["sumcheck_round"], 383 - 2)
        self.assertAlmostEqual(b3["sumcheck_round"] - b7["sumcheck_round"], 1)

    def test_best_s_max(self):
        # Widening s past 512 equals the s <= 512 answer when the optimum is below 512,
        # and the cap-based pruning in best() equals a plain scan of every s.
        f = Field(P383, 1, 48, None)
        st = Stmt(5000, 6000, 3)
        a, b = best(128, 4096, f, st), best(128, 4096, f, st, 2048)
        self.assertLess(a["s"], 512)
        self.assertEqual(a, b)
        rows = [r for r in (size(128, 4096, s, f, st) for s in range(1, 2049)) if r]
        self.assertEqual(b, min(rows, key=lambda r: (r["expected"], r["s"])))


if __name__ == "__main__":
    unittest.main()
