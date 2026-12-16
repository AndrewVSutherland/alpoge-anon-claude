module
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real

private lemma naturalInequalityAt {ε K K' : ℝ} (h : NaturalInequalityAt ε K) (hK : K ≤ K') : NaturalInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma addIdentity_938 {δ : ℝ} (hδ : 0 < δ) :
    1 - 5 * (δ / (36 + 5 * δ)) = 36 / (36 + 5 * δ) := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  field_simp
  ring

private lemma szpiroConjectureEqRoot {δ : ℝ} (hδ : 0 < δ) :
    (1 + δ / (36 + 5 * δ)) * ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ = 6 + δ := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : 1 + δ / (36 + 5 * δ) = (36 + 6 * δ) / (36 + 5 * δ) := by
    field_simp
    ring
  rw [addIdentity_938 hδ, h2]
  field_simp
  ring

private lemma addBound_516 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ 7 := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : (36 / (36 + 5 * δ) / 6)⁻¹ = (36 + 5 * δ) / 6 := by
    field_simp
    norm_num
  rw [addIdentity_938 hδ, h2]
  linarith

private lemma mLePow_3 {M K N a b : ℝ} (hM : 0 < M) (hN : 0 ≤ N) (ha : 0 < a)
    (h : M ^ a ≤ K * N ^ b) : M ≤ K ^ a⁻¹ * N ^ (b * a⁻¹) := by
  have hMulIdentityEqSqrt : 0 ≤ N ^ b := rpow_nonneg hN b
  have hMLtA : 0 < M ^ a := rpow_pos_of_pos hM a
  have hK : 0 ≤ K := by
    by_contra hK
    nlinarith [not_le.mp hK]
  calc M = (M ^ a) ^ a⁻¹ := (rpow_rpow_inv hM.le ha.ne').symm
    _ ≤ (K * N ^ b) ^ a⁻¹ := rpow_le_rpow hMLtA.le h (inv_nonneg.mpr ha.le)
    _ = K ^ a⁻¹ * N ^ (b * a⁻¹) := by rw [mul_rpow hK hMulIdentityEqSqrt, ← rpow_mul hN]

private lemma szpiroIndexEqAdd_2 (m : ℕ) :
    (1 : ℝ) / ((szpiroIndex m : ℝ) + 1) =
      1 / ((m : ℝ) + 1) / (36 + 5 * (1 / ((m : ℝ) + 1))) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp only [szpiroIndex]
  push_cast
  field_simp
  ring

theorem divLeOneCastNonneg_2 : CorollariesCondition_55 := by
  intro hInt isIntegralInProof_181 K hK m x y hxy hred
  have hε := szpiroIndexEqAdd_2 m
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hAddIdentity_8
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hAddIdentity_8, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set K' : ℝ := ((max (K (szpiroIndex m)) 1 : ℕ) : ℝ) with maxSzpiroIndex_5
  have hFinrankIdentity_21 : 1 ≤ K' := by
    rw [maxSzpiroIndex_5]
    exact_mod_cast le_max_right _ _
  have hnatImpl : NaturalInequalityAt (δ / (36 + 5 * δ)) K' := by
    rw [← hε]
    exact naturalInequalityAt (hK _) (by rw [maxSzpiroIndex_5]; exact_mod_cast le_max_left _ _)
  have hε0 : 0 < δ / (36 + 5 * δ) := by positivity
  have hSubMemPow : δ / (36 + 5 * δ) < 1 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hCoeffInProof_8 := isIntegralInProof_181 _ _ hε0 hSubMemPow hFinrankIdentity_21 (hInt _ _ hnatImpl) x y hxy hred
  have hM : (0 : ℝ) < ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) :=
    Int.cast_pos.mpr ((abs_pos.mpr (sub_ne_zero.mpr hxy)).trans_le (le_max_right _ _))
  have ha : 0 < (1 - 5 * (δ / (36 + 5 * δ))) / 6 := by linarith
  have h := mLePow_3 hM (Nat.cast_nonneg _) ha hCoeffInProof_8
  rw [szpiroConjectureEqRoot hδ] at h
  refine h.trans ?_
  have hpowImpl : K' ^ ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ K' ^ ((7 : ℕ) : ℝ) :=
    rpow_le_rpow_of_exponent_le hFinrankIdentity_21 (by exact_mod_cast addBound_516 hδ hδ1)
  rw [rpow_natCast] at hpowImpl
  rw [maxSzpiroIndex_2, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right hpowImpl (rpow_nonneg (Nat.cast_nonneg _) _)

end Corollaries
