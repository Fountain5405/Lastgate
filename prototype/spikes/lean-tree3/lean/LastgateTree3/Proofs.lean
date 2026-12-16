import Mathlib
import LastgateTree3.Statements

namespace Lastgate.Tree3.Proofs

open Lastgate.Tree3

theorem place_zero {F : Type} {dw : ℕ} (cur a b : Digest F dw) :
    place (0 : Fin 3) cur a b = (cur, a, b) := rfl

theorem place_one {F : Type} {dw : ℕ} (cur a b : Digest F dw) :
    place (1 : Fin 3) cur a b = (a, cur, b) := rfl

theorem place_two {F : Type} {dw : ℕ} (cur a b : Digest F dw) :
    place (2 : Fin 3) cur a b = (a, b, cur) := rfl

theorem indexNat_nil : indexNat [] = 0 := by
  simp [indexNat]

theorem indexNat_cons (k : Fin 3) (ks : List (Fin 3)) :
    indexNat (k :: ks) = k.val + 3 * indexNat ks := by
  simp only [indexNat, List.length_cons, Fin.sum_univ_succ, Finset.mul_sum]
  simp [pow_succ, mul_comm, mul_assoc]

theorem indexField_cons {F : Type} [Field F] {dw : ℕ} (c : LevelCells F dw)
    (cs : List (LevelCells F dw)) :
    indexField (c :: cs) = c.t + 3 * indexField cs := by
  simp only [indexField, List.length_cons, Fin.sum_univ_succ, Finset.mul_sum]
  simp [pow_succ, mul_comm, mul_assoc]

theorem slots_of_trit {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {dw : ℕ} (k : Fin 3) {q : F}
    {cur a b d0 d2 : Digest F dw} (hq : q = (k.val : F) * ((k.val : F) - 1))
    (hp : placeRows (k.val : F) q cur a b d0 d2) :
    slots cur a b d0 d2 = place k cur a b := by
  have h22 : (2 : F) / 2 = 1 := div_self h2
  have hd0 : ∀ j, d0 j = (cur j - a j) * e0 (k.val : F) q := fun j => (hp j).1
  have hd2 : ∀ j, d2 j = (cur j - b j) * e2 q := fun j => (hp j).2
  fin_cases k
  · norm_num [e0, e2, hq] at hd0 hd2
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;>
      simp [slots, place_zero, hd0, hd2]
  · norm_num [e0, e2, hq] at hd0 hd2
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;>
      simp [slots, place_one, hd0, hd2]
  · norm_num [e0, e2, hq, h22] at hd0 hd2
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_)) <;>
      simp [slots, place_two, hd0, hd2]

theorem level_of_rows {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {dw : ℕ} {t q : F}
    {cur a b d0 d2 : Digest F dw} (h : levelRows t q cur a b d0 d2) :
    ∃ k : Fin 3, t = (k.val : F) ∧ slots cur a b d0 d2 = place k cur a b := by
  obtain ⟨⟨hq, ht⟩, hp⟩ := h
  have hprod : t * (t - 1) * (t - 2) = 0 := hq ▸ ht
  have hk : ∃ k : Fin 3, t = (k.val : F) := by
    rcases mul_eq_zero.1 hprod with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [sub_eq_zero.1 h]⟩
    · exact ⟨2, by simp [sub_eq_zero.1 h]⟩
  obtain ⟨k, rfl⟩ := hk
  exact ⟨k, rfl, slots_of_trit h2 k hq hp⟩

theorem levelSound : LevelSound := by
  intro F _ h2 dw t q cur a b d0 d2 h
  exact level_of_rows h2 h

theorem levelComplete : LevelComplete := by
  intro F _ h2 dw k cur a b
  let q : F := (k.val : F) * ((k.val : F) - 1)
  have hp : placeRows (k.val : F) q cur a b (fun j => (cur j - a j) * e0 (k.val : F) q)
      (fun j => (cur j - b j) * e2 q) := fun j => ⟨rfl, rfl⟩
  refine ⟨q, _, _, ⟨⟨rfl, ?_⟩, hp⟩, slots_of_trit h2 k rfl hp⟩
  fin_cases k <;> norm_num [q]

theorem indexBound : IndexBound := by
  intro ts
  induction ts with
  | nil => simp [indexNat_nil]
  | cons k ks ih =>
    rw [indexNat_cons, List.length_cons, pow_succ]
    have := k.isLt
    omega

theorem indexNat_inj : ∀ ts us : List (Fin 3), ts.length = us.length →
    indexNat ts = indexNat us → ts = us
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | k :: ks, l :: ls, h, he => by
    rw [indexNat_cons, indexNat_cons] at he
    have hk := k.isLt
    have hl := l.isLt
    have h1 : k.val = l.val := by omega
    have h2 : indexNat ks = indexNat ls := by omega
    rw [Fin.ext h1, indexNat_inj ks ls (by simpa using h) h2]

theorem indexInjective : IndexInjective := by
  intro n ts us hlen hn he
  rw [ZMod.natCast_eq_natCast_iff'] at he
  have hts := indexBound ts
  have hus := indexBound us
  rw [← hlen] at hus
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he
  exact indexNat_inj ts us hlen he

theorem three_pow_lt_p : (3 : ℕ) ^ 21 < pSuite1 := by
  have h1 : (2 : ℕ) ^ 34 ≤ 2 ^ 383 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h2 : (3 : ℕ) ^ 21 + 187 < 2 ^ 34 := by norm_num
  unfold pSuite1
  generalize (2 : ℕ) ^ 383 = x at h1 ⊢
  generalize (2 : ℕ) ^ 34 = z at h1 h2
  generalize (3 : ℕ) ^ 21 = y at h2 ⊢
  omega

theorem numbers : Numbers := by
  refine ⟨three_pow_lt_p, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem pathSound : PathSound := by
  intro F _ h2 dw H leaf root cs
  induction cs generalizing leaf with
  | nil =>
    intro h
    refine ⟨[], rfl, rfl, ?_, ?_⟩
    · simpa [pathRows, refRoot] using h.symm
    · simp [indexField, indexNat]
  | cons c cs ih =>
    intro h
    obtain ⟨hl, hr⟩ := h
    obtain ⟨k, hk, hs⟩ := level_of_rows h2 hl
    obtain ⟨ks, hlen, ht, hroot, hidx⟩ := ih _ hr
    refine ⟨k :: ks, by simp [hlen], by simp [hk, ht], ?_, ?_⟩
    · simp only [List.map_cons, List.zip_cons_cons, refRoot]
      rw [← hs]
      exact hroot
    · rw [indexField_cons, indexNat_cons, hidx, hk]
      push_cast
      ring

theorem pathComplete : PathComplete := by
  intro F _ h2 dw H leaf levels
  induction levels generalizing leaf with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons l rest ih =>
    obtain ⟨k, a, b⟩ := l
    obtain ⟨q, d0, d2, hrows, hs⟩ := levelComplete F h2 dw k leaf a b
    obtain ⟨cs, hcs, hmap⟩ := ih (H (place k leaf a b))
    refine ⟨⟨(k.val : F), q, a, b, d0, d2⟩ :: cs, ⟨hrows, ?_⟩, by simp [hmap]⟩
    rw [hs]
    exact hcs

theorem two_ne_zero_Fp : (2 : Fp) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod pSuite1) = ((0 : ℕ) : ZMod pSuite1) := by exact_mod_cast h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  have hp : 2 < pSuite1 := lt_of_le_of_lt (by norm_num) three_pow_lt_p
  rw [Nat.mod_eq_of_lt hp, Nat.zero_mod] at h'
  exact absurd h' (by norm_num)

theorem headline : Headline := by
  intro hp dw H leaf root cs hlen h
  obtain ⟨ks, hks, ht, hroot, hidx⟩ := pathSound Fp two_ne_zero_Fp dw H leaf root cs h
  have hk21 : ks.length = 21 := hks.trans hlen
  have hb : indexNat ks < 3 ^ 21 := by
    have := indexBound ks
    rwa [hk21] at this
  refine ⟨ks, hk21, ht, hroot, hidx, hb, ?_⟩
  intro us hus he
  have hn : 3 ^ us.length ≤ pSuite1 := by
    rw [hus]
    exact numbers.1.le
  exact indexInjective pSuite1 us ks (hus.trans hk21.symm) hn (he.trans hidx)

theorem sanityIndex : SanityIndex := by
  simp [SanityIndex, indexNat_cons, indexNat_nil]

theorem sanityPlace : SanityPlace := by
  refine ⟨funext fun j => ?_, funext fun j => ?_⟩ <;>
    simp [refRoot, place_zero, place_one, place_two]

end Lastgate.Tree3.Proofs
