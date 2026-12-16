module
public import P.DiophantineApplications.SuperellipticHeights.Superelliptic
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum
public import P.DiophantineApplications.SuperellipticHeights.LogarithmicRadicalLeLogIdeal
public import P.DiophantineApplications.SuperellipticHeights.LogBound
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum2
public import P.DiophantineApplications.SuperellipticHeights.AevalEqIntermediateField

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain Module Polynomial AbcStatement

private noncomputable def corollariesInProof_285 (A B : ℤ) : ℤ[X] := X ^ 3 + C A * X + C B

private theorem castRingHomEqPow (A B : ℤ) :
    (corollariesInProof_285 A B).map (Int.castRingHom ℚ) = X ^ 3 + C (A : ℚ) * X + C (B : ℚ) := by
  simp [corollariesInProof_285]

private theorem separableInProof_6 {a b : ℚ} (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (X ^ 3 + C a * X + C b : ℚ[X]).Separable := by
  have hd : derivative (X ^ 3 + C a * X + C b : ℚ[X]) = 3 * X ^ 2 + C a := by
    simp only [derivative_add, derivative_X_pow, derivative_mul, derivative_C, derivative_X]
    simp only [Nat.cast_ofNat, zero_mul, mul_one, zero_add, add_zero]
    rw [show (C 3 : ℚ[X]) = 3 from map_ofNat C 3]
  have key : (-18 * C a * X + 27 * C b) * (X ^ 3 + C a * X + C b) +
      (6 * C a * X ^ 2 - 9 * C b * X + 4 * C a ^ 2) * (3 * X ^ 2 + C a) =
      C (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  refine ⟨C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (-18 * C a * X + 27 * C b),
    C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * (6 * C a * X ^ 2 - 9 * C b * X + 4 * C a ^ 2), ?_⟩
  have hinv : C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * C (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hD, C_1]
  rw [hd]
  linear_combination C (4 * a ^ 3 + 27 * b ^ 2)⁻¹ * key + hinv

theorem logCastRingHom : CorollariesCondition_370 := by
  rintro ⟨c, hc⟩
  refine ⟨|c| * (1 / Real.log 2 + 4), ?_⟩
  intro A B x y hD hxy H hA hB
  set f : ℚ[X] := (corollariesInProof_285 A B).map (Int.castRingHom ℚ) with hfdefImpl
  have hf : f = X ^ 3 + C (A : ℚ) * X + C (B : ℚ) := castRingHomEqPow A B
  have hAdjoinMembership_3 : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hD
  have hmonImpl : f.Monic := by rw [hf]; monicity!
  have hdegImpl : f.natDegree = 3 := by rw [hf]; compute_degree!
  have hsq : Squarefree f := by rw [hf]; exact (separableInProof_6 hAdjoinMembership_3).squarefree
  have hint : ∀ i, IsIntegral ℤ (f.coeff i) := by
    intro i
    rw [hfdefImpl, coeff_map, eq_intCast, ← eq_intCast (algebraMap ℤ ℚ)]
    exact isIntegral_algebraMap
  have hSI : ∀ n : ℤ, ValuationCondition_5 (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) (n : ℚ) := by
    intro n v _
    have : (n : ℚ) = algebraMap (𝓞 ℚ) ℚ (n : 𝓞 ℚ) := by simp
    rw [this]
    exact v.valuation_le_one _
  have heq : (y : ℚ) ^ 2 = f.eval (x : ℚ) := by
    rw [hf]; simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]; exact_mod_cast hxy
  have h := hc ℚ (finrank_self ℚ) f hmonImpl hdegImpl hsq hint ∅ 2 x y rfl (hSI x) (hSI y) heq
  simp only [Rat.numberField_discr, Int.cast_one, abs_one, Real.log_one, add_zero,
    logIdeal_2, Finset.sum_empty, zero_div] at h
  rw [natAbsBound] at h
  set L := Real.log (max H 2) with hL
  have hLogIdentity_3 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (le_max_right _ _)
  have hcoeff : ∀ i ∈ Finset.range (f.natDegree + 1), ht (f.coeff i) ≤ L := by
    intro i hi
    rw [hdegImpl, Finset.mem_range] at hi
    rw [hfdefImpl, coeff_map, eq_intCast, natAbsBound]
    apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _))
    apply max_le _ (le_trans one_le_two (le_max_right _ _))
    have hComputableGt_2 : |(A : ℝ)| ≤ max H 2 := le_trans hA (le_max_left _ _)
    have hCoeffBound : |(B : ℝ)| ≤ max H 2 := le_trans hB (le_max_left _ _)
    have h2 : (0 : ℝ) ≤ max H 2 := le_trans zero_le_two (le_max_right _ _)
    have h1 : (1 : ℝ) ≤ max H 2 := le_trans one_le_two (le_max_right _ _)
    interval_cases i <;>
      simp only [corollariesInProof_285, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] <;>
      norm_num [hComputableGt_2, hCoeffBound, h1]
  have hsum : rangeNatDegree_4 f ≤ 4 * L := by
    have := Finset.sum_le_card_nsmul _ _ _ hcoeff
    simpa [rangeNatDegree_4, hdegImpl] using this
  have hRangeEqSumNonneg : 0 ≤ rangeNatDegree_4 f := Finset.sum_nonneg fun i _ => valueNonneg_2 _
  calc Real.log (max |(x : ℝ)| 1) ≤ c * (1 + rangeNatDegree_4 f) := by simpa using h
    _ ≤ |c| * (1 + rangeNatDegree_4 f) :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
    _ ≤ |c| * (L / Real.log 2 + 4 * L) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
        have : 1 ≤ L / Real.log 2 := (one_le_div hLogIdentity_3).2 hL2
        linarith
    _ = |c| * (1 / Real.log 2 + 4) * L := by ring

end Corollaries
