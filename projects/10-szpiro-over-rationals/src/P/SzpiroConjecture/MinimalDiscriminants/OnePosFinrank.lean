module

public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum

public section

namespace Corollaries

open AbcStatement Height IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma condExpEqZero {v : HeightOneSpectrum (𝓞 F)}
    {W : WeierstrassCurve F} (h : minDiscOrd v W = 0) : condExp v W = 0 := by
  simp [condExp, h]

private lemma condExpBound (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) :
    condExp v W ≤ 2 := by
  unfold condExp
  split_ifs <;> norm_num

private lemma logTameCondLeLog {S : Finset (HeightOneSpectrum (𝓞 F))}
    {W : WeierstrassCurve F} (hS : ∀ v ∉ S, minDiscOrd v W = 0) :
    logTameCond W ≤ (∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold logTameCond
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast condExpBound v W)
      (log_natCast_nonneg _)
  · intro v hvImpl
    by_contra hvSImpl
    exact hvImpl (by simp [condExpEqZero (hS v hvSImpl)])

theorem onePosFinrank_2 : CorollariesCondition_190 := by
  intro hJImpl F _ _ S
  obtain ⟨A, hA⟩ := hJImpl 1 one_pos (finrank ℚ F)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine (finite_setOfPred_logHeight₁_le F
    (((6 + 1) * ((∑ v ∈ S, 2 * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
      A * (1 + log |(discr F : ℝ)|)) * finrank ℚ F)).subset ?_
  rintro j ⟨W, hΔ, rfl, hS⟩
  change logHeight₁ (jInv W) ≤ _
  rw [← div_le_iff₀ hd]
  calc logHeight₁ (jInv W) / finrank ℚ F = ht (jInv W) := rfl
    _ ≤ (6 + 1) * logTameCond W + A * (1 + log |(discr F : ℝ)|) := hA F rfl W hΔ
    _ ≤ _ := by gcongr; exact logTameCondLeLog hS

end Corollaries
