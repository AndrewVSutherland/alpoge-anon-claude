module
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition

public section

namespace Corollaries

open AbcStatement

private lemma naturalInequalityAt {ε K K' : ℝ} (h : NaturalInequalityAt ε K) (hK : K ≤ K') : NaturalInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma maxLeTrans (x y k : ℤ) :
    |(x : ℝ)| ^ 3 ≤ ((max (max (|x| ^ 3) (y ^ 2)) |k| : ℤ) : ℝ) := by
  have h : |x| ^ 3 ≤ max (max (|x| ^ 3) (y ^ 2)) |k| :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  exact_mod_cast h

private lemma maxRpowLeRpow (ε K : ℝ) (hε : ε < 1 / 5) (hK : MaxCondition_18 ε K) (x y : ℤ)
    (hxy : x ^ 3 ≠ y ^ 2) :
    |(x : ℝ)| ^ ((1 - 5 * ε) / 2) ≤ K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε) := by
  have he : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have h1 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) ≤
      ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) :=
    Real.rpow_le_rpow (by positivity) (maxLeTrans x y _) he
  have h2 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) = |(x : ℝ)| ^ ((1 - 5 * ε) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  rw [← h2]
  exact h1.trans (hK x y hxy)

private lemma addIdentity_693 (c : ℝ) (hc : 0 < c) :
    (1 - 5 * (1 / (36 * c + 5))) / 2 = 18 * c / (36 * c + 5) := by
  have h : 36 * c + 5 ≠ 0 := by linarith
  field_simp
  ring

private lemma szpiroConjectureEqRoot (c : ℝ) (hc : 0 < c) :
    (1 + 1 / (36 * c + 5)) * ((36 * c + 5) / (18 * c)) = 2 + 1 / (3 * c) := by
  have h : 36 * c + 5 ≠ 0 := by linarith
  have h' : c ≠ 0 := hc.ne'
  field_simp
  ring

theorem szpiroIndexCastNonneg_2 : CorollariesCondition_94 := by
  intro hInt isIntegralInProof_181 K hK m x y hxy
  set ε : ℝ := 1 / ((szpiroIndex m : ℝ) + 1) with hε
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set c : ℝ := (m : ℝ) + 1 with hc
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hInfinitePlace : ε = 1 / (36 * c + 5) := by
    rw [hε, hc, szpiroIndex]
    push_cast
    ring
  have hε0 : 0 < ε := by rw [hInfinitePlace]; positivity
  have hLtInProof_11 : ε < 1 / 5 := by
    rw [hInfinitePlace, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  set K' : ℕ := max (K (szpiroIndex m)) 1 with hK'
  have hK1 : (1 : ℝ) ≤ K' := by exact_mod_cast le_max_right _ _
  have naturalInequalityAt_7 : NaturalInequalityAt ε K' :=
    naturalInequalityAt (hK (szpiroIndex m)) (by exact_mod_cast le_max_left _ _)
  have rpowNonneg_3 : MaxCondition_18 ε K' := isIntegralInProof_181 ε K' hε0 hLtInProof_11 hK1 (hInt ε K' naturalInequalityAt_7)
  set a : ℝ := (1 - 5 * ε) / 2 with ha
  have hAEqAeval : a = 18 * c / (36 * c + 5) := by rw [ha, hInfinitePlace]; exact addIdentity_693 c hc0
  have ha0 : 0 < a := by rw [hAEqAeval]; positivity
  have hPBound_8 : a⁻¹ = (36 * c + 5) / (18 * c) := by rw [hAEqAeval, inv_div]
  have hByIdentity_844 : a⁻¹ ≤ 3 := by
    rw [hPBound_8, div_le_iff₀ (by positivity)]
    linarith
  have hexpImpl : (1 + ε) * a⁻¹ = 2 + 1 / (3 * c) := by
    rw [hPBound_8, hInfinitePlace]; exact szpiroConjectureEqRoot c hc0
  set k : ℝ := |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| with hk
  have hk1Impl : 1 ≤ k := by
    have h : (1 : ℤ) ≤ |x ^ 3 - y ^ 2| := Int.one_le_abs (sub_ne_zero.mpr hxy)
    rw [hk, ← Int.cast_abs]
    exact_mod_cast h
  have hk0Impl : 0 < k := by linarith
  have hmainImpl : |(x : ℝ)| ^ a ≤ K' * k ^ (1 + ε) := maxRpowLeRpow ε K' hLtInProof_11 rpowNonneg_3 x y hxy
  have hK0 : (0 : ℝ) ≤ K' := by linarith
  have hconst : ((maxSzpiroIndex_3 K m : ℕ) : ℝ) = (K' : ℝ) ^ (3 : ℝ) := by
    rw [maxSzpiroIndex_3, ← hK']
    push_cast
    exact (Real.rpow_natCast (K' : ℝ) 3).symm
  have hKle : (K' : ℝ) ^ a⁻¹ ≤ (K' : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hK1 hByIdentity_844
  have hkle : k ^ (2 + 1 / (3 * c)) ≤ k ^ (2 + 1 / c) := by
    refine Real.rpow_le_rpow_of_exponent_le hk1Impl ?_
    have : 1 / (3 * c) ≤ 1 / c := one_div_le_one_div_of_le hc0 (by linarith)
    linarith
  rw [hconst]
  calc |(x : ℝ)| = (|(x : ℝ)| ^ a) ^ a⁻¹ :=
        (Real.rpow_rpow_inv (abs_nonneg _) ha0.ne').symm
    _ ≤ (K' * k ^ (1 + ε)) ^ a⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hmainImpl (inv_nonneg.mpr ha0.le)
    _ = (K' : ℝ) ^ a⁻¹ * k ^ ((1 + ε) * a⁻¹) := by
        rw [Real.mul_rpow hK0 (Real.rpow_nonneg hk0Impl.le _), ← Real.rpow_mul hk0Impl.le]
    _ = (K' : ℝ) ^ a⁻¹ * k ^ (2 + 1 / (3 * c)) := by rw [hexpImpl]
    _ ≤ (K' : ℝ) ^ (3 : ℝ) * k ^ (2 + 1 / c) :=
        mul_le_mul hKle hkle (Real.rpow_nonneg hk0Impl.le _) (Real.rpow_nonneg hK0 _)

end Corollaries
