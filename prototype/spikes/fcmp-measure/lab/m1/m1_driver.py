# fcmp-hash-measure M1 driver. Run: python3 -I m1_driver.py (from this folder).
# poseidon_rounds.py = hadeshash code/calc_round_numbers.py (commit 208b5a164c6a) lines 1-2 and 4-83
# verbatim; line 3 (import Crypto.Util.number, used only by the file's own getPrime examples) dropped.
import sys, math
sys.path.insert(0, ".")
from poseidon_rounds import calc_final_numbers_fixed

FIELDS = {"p": (2**383 - 187, (7,)),
          "q": (2**383 - 1808448902127852714856929094364657048653495778980745045745, (3, 5, 7)),
          "r": (2**382 - 105, (5, 7))}

# Re-implementations (plain Python, NOT the reference scripts run under Sage):
def rescue_prime_rounds(m, capacity, sec, alpha):
    # Marvellous rescue_prime.sage (commit b265d9a98d85) get_number_of_rounds, lines 20-31,
    # with Sage ^ -> **, binomial -> math.comb, floor/ceil -> math.
    rate = m - capacity
    dcon = lambda N: math.floor(0.5 * (alpha - 1) * m * (N - 1) + 2)
    v = lambda N: m * (N - 1) + rate
    target = 2**sec
    for l1 in range(1, 25):
        if math.comb(v(l1) + dcon(l1), v(l1))**2 > target:
            break
    return math.ceil(1.5 * max(5, l1))

def anemoi_rounds(s, l, alpha):
    # anemoi-hash anemoi.sage (commit 3e86ff0cafa5) get_n_rounds, lines 48-66, binomial -> math.comb.
    kappa = {3: 1, 5: 2, 7: 4, 9: 7, 11: 9}
    r, complexity = 0, 0
    while complexity < 2**s:
        r += 1
        complexity = math.comb(4*l*r + kappa[alpha], 2*l*r)**2
    r += 2
    r += min(5, l + 1)
    return max(8, r)

print("field alpha t M | Poseidon R_F R_P (sbox cost) [reference script, security margin on] | Rescue-Prime N [re-impl] | Anemoi rounds [re-impl; t=2l]")
for name, (p, alphas) in FIELDS.items():
    for alpha in alphas:
        assert math.gcd(alpha, p - 1) == 1, (name, alpha)
        for t in (3, 4):
            for M in (128, 192):
                RF, RP, sb, _ = calc_final_numbers_fixed(p, t, alpha, M, True)
                RFn, RPn, _, _ = calc_final_numbers_fixed(p, t, alpha, M, False)
                rp = rescue_prime_rounds(t, 1, M, alpha)
                an = anemoi_rounds(M, t // 2, alpha) if t % 2 == 0 else "n/a (odd width)"
                print(f"{name} {alpha} {t} {M} | {RF} {RP} ({sb}); no margin {RFn} {RPn} | {rp} | {an}")
