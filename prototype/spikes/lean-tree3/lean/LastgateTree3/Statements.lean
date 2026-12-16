import Mathlib

/-!
# Lastgate: the 3-ary hash-tree rows (statements only)

Source: SPEC.md section 11 and prototype/spikes/count-383/ARITY.md section 2 (jamtis branch).
Every claim is a `Prop` definition. This file proves nothing; proofs are in
`LastgateTree3/Proofs.lean` and are checked against these definitions by `Check.lean`.
Plain-language text: ../../STATEMENTS.md.
-/

namespace Lastgate.Tree3

/-- A digest: `dw` field elements. Suite 1 has `dw = 1`. -/
abbrev Digest (F : Type) (dw : ℕ) := Fin dw → F

section Rows
variable {F : Type} [Field F] {dw : ℕ}

/-- Rows R1 and R2: `q = t(t − 1)` and `q(t − 2) = 0`. -/
def tritRows (t q : F) : Prop :=
  q = t * (t - 1) ∧ q * (t - 2) = 0

/-- The affine indicator `e0 = q/2 − t + 1`. -/
def e0 (t q : F) : F := q / 2 - t + 1

/-- The affine indicator `e2 = q/2`. -/
def e2 (q : F) : F := q / 2

/-- Rows R3 and R4, once per digest element `j`:
`d0 j = (cur j − a j)·e0` and `d2 j = (cur j − b j)·e2`. -/
def placeRows (t q : F) (cur a b d0 d2 : Digest F dw) : Prop :=
  ∀ j : Fin dw, d0 j = (cur j - a j) * e0 t q ∧ d2 j = (cur j - b j) * e2 q

/-- The four rows of one level. -/
def levelRows (t q : F) (cur a b d0 d2 : Digest F dw) : Prop :=
  tritRows t q ∧ placeRows t q cur a b d0 d2

/-- The slots (L, M, R), affine in the cells: `L = a + d0`, `M = cur − d0 − d2`, `R = b + d2`. -/
def slots (cur a b d0 d2 : Digest F dw) : Digest F dw × Digest F dw × Digest F dw :=
  (a + d0, cur - d0 - d2, b + d2)

/-- The reference placement (SPEC section 11 sibling convention): `cur` goes in slot `k`;
the siblings `a` (lower free slot) and `b` (higher free slot) fill the other two. -/
def place (k : Fin 3) (cur a b : Digest F dw) : Digest F dw × Digest F dw × Digest F dw :=
  match k.val with
  | 0 => (cur, a, b)
  | 1 => (a, cur, b)
  | _ => (a, b, cur)

end Rows

/-- The integer index of a trit list, least significant (leaf level) first: `Σ_i 3^i · t_i`. -/
def indexNat (ts : List (Fin 3)) : ℕ :=
  ∑ i : Fin ts.length, 3 ^ (i : ℕ) * (ts[i]).val

/-- The cells of one tree level, as the prover supplies them. -/
structure LevelCells (F : Type) (dw : ℕ) where
  t : F
  q : F
  a : Digest F dw
  b : Digest F dw
  d0 : Digest F dw
  d2 : Digest F dw

section Path
variable {F : Type} [Field F] {dw : ℕ}

/-- The rows along a path, leaf level first: each level's rows hold, its slots are hashed
into the next level's `cur`, and the last `cur` is the root. -/
def pathRows (H : Digest F dw × Digest F dw × Digest F dw → Digest F dw) :
    Digest F dw → List (LevelCells F dw) → Digest F dw → Prop
  | cur, [], root => cur = root
  | cur, c :: cs, root =>
      levelRows c.t c.q cur c.a c.b c.d0 c.d2 ∧
      pathRows H (H (slots cur c.a c.b c.d0 c.d2)) cs root

/-- The reference root: from the leaf, level by level (leaf level first), put the running
node in slot `k` beside the siblings `a`, `b`, and hash. -/
def refRoot (H : Digest F dw × Digest F dw × Digest F dw → Digest F dw) :
    Digest F dw → List (Fin 3 × Digest F dw × Digest F dw) → Digest F dw
  | cur, [] => cur
  | cur, (k, a, b) :: rest => refRoot H (H (place k cur a b)) rest

/-- The index as the hash statement forms it, in the field, from the trit cells. -/
def indexField (cs : List (LevelCells F dw)) : F :=
  ∑ i : Fin cs.length, (3 : F) ^ (i : ℕ) * (cs[i]).t

end Path

/-- Suite 1's prime. -/
def pSuite1 : ℕ := 2 ^ 383 - 187

abbrev Fp : Type := ZMod pSuite1

/-! ## The claims -/

/-- Level soundness: the rows force a trit and put `cur` in slot `t`. -/
def LevelSound : Prop :=
  ∀ (F : Type) [Field F], (2 : F) ≠ 0 →
  ∀ (dw : ℕ) (t q : F) (cur a b d0 d2 : Digest F dw),
    levelRows t q cur a b d0 d2 →
    ∃ k : Fin 3, t = (k.val : F) ∧ slots cur a b d0 d2 = place k cur a b

/-- Level completeness: an honest prover can satisfy the rows for every trit. -/
def LevelComplete : Prop :=
  ∀ (F : Type) [Field F], (2 : F) ≠ 0 →
  ∀ (dw : ℕ) (k : Fin 3) (cur a b : Digest F dw),
    ∃ (q : F) (d0 d2 : Digest F dw),
      levelRows (k.val : F) q cur a b d0 d2 ∧ slots cur a b d0 d2 = place k cur a b

/-- The integer index of `D` trits is below `3^D`. -/
def IndexBound : Prop :=
  ∀ ts : List (Fin 3), indexNat ts < 3 ^ ts.length

/-- Different trit lists of equal length `D` give different indices in `ZMod n` when `3^D ≤ n`. -/
def IndexInjective : Prop :=
  ∀ (n : ℕ) (ts us : List (Fin 3)), ts.length = us.length → 3 ^ ts.length ≤ n →
    ((indexNat ts : ℕ) : ZMod n) = ((indexNat us : ℕ) : ZMod n) → ts = us

/-- The numeric facts SPEC section 11 and its table cite. -/
def Numbers : Prop :=
  (3 : ℕ) ^ 21 < pSuite1 ∧ (3 : ℕ) ^ 21 < 2 ^ 64 ∧ (3 : ℕ) ^ 40 < 2 ^ 64 ∧
  (2 : ℕ) ^ 64 < 3 ^ 41 ∧ (3 : ℕ) ^ 20 < 2 ^ 32 ∧ (2 : ℕ) ^ 32 < 3 ^ 21

/-- Path soundness: if the rows hold along a path, the root is the reference root for the
trits the cells hold, and the field index equals the integer index of those trits. -/
def PathSound : Prop :=
  ∀ (F : Type) [Field F], (2 : F) ≠ 0 →
  ∀ (dw : ℕ) (H : Digest F dw × Digest F dw × Digest F dw → Digest F dw)
    (leaf root : Digest F dw) (cs : List (LevelCells F dw)),
    pathRows H leaf cs root →
    ∃ ks : List (Fin 3), ks.length = cs.length ∧
      cs.map LevelCells.t = ks.map (fun k => (k.val : F)) ∧
      root = refRoot H leaf (ks.zip (cs.map fun c => (c.a, c.b))) ∧
      indexField cs = ((indexNat ks : ℕ) : F)

/-- Path completeness: for any trits and siblings, honest cells satisfy the rows and reach
the reference root. -/
def PathComplete : Prop :=
  ∀ (F : Type) [Field F], (2 : F) ≠ 0 →
  ∀ (dw : ℕ) (H : Digest F dw × Digest F dw × Digest F dw → Digest F dw)
    (leaf : Digest F dw) (levels : List (Fin 3 × Digest F dw × Digest F dw)),
    ∃ cs : List (LevelCells F dw),
      pathRows H leaf cs (refRoot H leaf levels) ∧
      cs.map (fun c => (c.t, c.a, c.b)) = levels.map (fun l => ((l.1.val : F), l.2.1, l.2.2))

/-- Headline, over F_p with p = 2^383 − 187 and depth 21, assuming p is prime: the rows fix
one trit list, the root is its reference root, the field index is its integer index (below
3^21), and no other trit list of length 21 has that field index. -/
def Headline : Prop :=
  ∀ [Fact (Nat.Prime pSuite1)],
  ∀ (dw : ℕ) (H : Digest Fp dw × Digest Fp dw × Digest Fp dw → Digest Fp dw)
    (leaf root : Digest Fp dw) (cs : List (LevelCells Fp dw)),
    cs.length = 21 → pathRows H leaf cs root →
    ∃ ks : List (Fin 3), ks.length = 21 ∧
      cs.map LevelCells.t = ks.map (fun k => (k.val : Fp)) ∧
      root = refRoot H leaf (ks.zip (cs.map fun c => (c.a, c.b))) ∧
      indexField cs = ((indexNat ks : ℕ) : Fp) ∧
      indexNat ks < 3 ^ 21 ∧
      ∀ us : List (Fin 3), us.length = 21 → ((indexNat us : ℕ) : Fp) = indexField cs → us = ks

/-- Sanity: digit order. `[1, 0, 2]` is 1 + 0·3 + 2·9. -/
def SanityIndex : Prop :=
  indexNat [1, 0, 2] = 19 ∧ indexNat [2, 2, 2] = 26

/-- Sanity: level order and slot order, using a position-revealing "hash" over ℚ. -/
def SanityPlace : Prop :=
  let H : Digest ℚ 1 × Digest ℚ 1 × Digest ℚ 1 → Digest ℚ 1 :=
    fun s _ => s.1 0 + 10 * s.2.1 0 + 100 * s.2.2 0
  let c : ℚ → Digest ℚ 1 := fun x _ => x
  refRoot H (c 1) [(1, c 2, c 3)] = c (2 + 10 * 1 + 100 * 3) ∧
  refRoot H (c 1) [(0, c 2, c 3), (2, c 4, c 5)] =
    c (4 + 10 * 5 + 100 * (1 + 10 * 2 + 100 * 3))

end Lastgate.Tree3
