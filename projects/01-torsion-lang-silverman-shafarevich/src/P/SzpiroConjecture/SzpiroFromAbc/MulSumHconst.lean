module

public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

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

theorem mulSumHconst : SzpiroIndexCondition := by
  intro A hH d F _ _ hd S W hΔ hS
  have hJImpl := hH d 0 F hd W hΔ
  have hAddIdentity_448 : (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = 7 := by norm_num
  rw [hAddIdentity_448] at hJImpl
  have hT := logTameCondLeLog hS
  rw [hd, ← Finset.mul_sum] at hT
  have hconst : ((szpiroIndexInProof_2 A d : ℕ) : ℝ) = (szpiroIndexInProof A d 0 : ℝ) := rfl
  have h7 : 7 * logTameCond W ≤ 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by
    calc 7 * logTameCond W
        ≤ 7 * ((2 * ∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d) := by gcongr
      _ = 14 * (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / d := by ring
  rw [hconst]
  linarith

end Corollaries
