"""Toy check: FCMP++ SA+L transcript distribution is identical for two
witnesses that fit the same statement (O~, I~, R, L), in a model where the
group is (Z_p, +) so every discrete log is trivial (an unbounded adversary).

Follows monero-oxide sal/mod.rs prove() (8 nonces: alpha, beta, delta, mu,
r_y, r_z, r_p, r_r_p). The challenge is a Fiat-Shamir style deterministic
function of statement and commitments, mapped to a nonzero element.
"""
import hashlib
import itertools
import sys
from collections import Counter

p = int(sys.argv[1]) if len(sys.argv) > 1 else 5
inv = lambda a: pow(a % p, p - 2, p)

G, T, U, V = 1, 2, 3, 4  # distinct nonzero "generators" (dlogs known)


def H(*vals):
    h = hashlib.sha256(repr(vals).encode()).digest()
    return 1 + int.from_bytes(h, "little") % (p - 1)  # nonzero challenge


def transcripts(stmt, w):
    O_t, I_t, R, L = stmt
    x, y_t, r_i, r_r_i = w
    c = Counter()
    for alpha, beta, delta, mu, r_y, r_z, r_p, r_r_p in itertools.product(range(p), repeat=8):
        P = (x * G + r_i * V + x * r_i * U + r_p * T) % p
        A = (alpha * G + beta * V + (alpha * r_i + beta * x) * U + delta * T) % p
        B = (alpha * beta * U + mu * T) % p
        R_O = (alpha * G + r_y * T) % p
        R_P = (r_z * U + r_r_p * T) % p
        R_L = (alpha * I_t - r_z * U) % p
        e = H(stmt, P, A, B, R_O, R_P, R_L)
        s_alpha = (alpha + e * x) % p
        s_beta = (beta + e * r_i) % p
        s_delta = (mu + e * delta + e * e * r_p) % p
        s_y = (r_y + e * y_t) % p
        s_z = (r_z + e * x * r_i) % p
        s_r_p = (r_r_p + e * (r_p - y_t - r_r_i)) % p
        # verifier equations (sanity)
        assert (e * e * P + e * A + B) % p == (s_alpha * e * G + s_beta * e * V + s_alpha * s_beta * U + s_delta * T) % p
        assert (R_O + e * O_t) % p == (s_alpha * G + s_y * T) % p
        assert (R_P + e * (P - O_t - R)) % p == (s_z * U + s_r_p * T) % p
        assert (R_L + e * L) % p == (s_alpha * I_t - s_z * U) % p
        c[(P, A, B, R_O, R_P, R_L, s_alpha, s_beta, s_delta, s_y, s_z, s_r_p)] += 1
    return c


# True output and re-randomisation
x, y = 2, 3
O = (x * G + y * T) % p
I = 1  # hash-to-point stand-in
L = (x * I) % p
r_o, r_i, r_r_i = 1, 2, 3
O_t = (O + r_o * T) % p
I_t = (I + r_i * U) % p
R = (r_i * V + r_r_i * T) % p
stmt = (O_t, I_t, R, L)
w_true = (x, (y + r_o) % p, r_i, r_r_i)

# Candidate output with a different key-image generator: solve for a witness
I_c = 3 if I != 3 else 2
x_c = (L * inv(I_c)) % p
r_i_c = ((I_t - I_c) * inv(U)) % p
r_r_i_c = ((R - r_i_c * V) * inv(T)) % p
y_t_c = ((O_t - x_c * G) * inv(T)) % p
w_cand = (x_c, y_t_c, r_i_c, r_r_i_c)
assert w_cand != w_true
# candidate witness fits the statement
assert (x_c * G + y_t_c * T) % p == O_t
assert (x_c * (I_t - r_i_c * U)) % p == L
assert (r_i_c * V + r_r_i_c * T) % p == R

c1 = transcripts(stmt, w_true)
c2 = transcripts(stmt, w_cand)
print("p =", p, "witnesses:", w_true, w_cand)
print("distinct transcripts:", len(c1), len(c2), "total:", sum(c1.values()), sum(c2.values()))
print("identical distributions:", c1 == c2)
