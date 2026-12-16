module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.WeierstrassCurveToAffine

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma valueNonneg_2 (x : F) : 0 ≤ ht x := by
  unfold ht
  positivity

private lemma oneLeLog_2 : 1 ≤ 1 + log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

private lemma logBound_458 (W : WeierstrassCurve F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v ∉ S, condExp v W ≤ 1) :
    heightOneSpectrumCondExp W ≤ (∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
  unfold heightOneSpectrumCondExp
  gcongr
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun v hvImpl ↦ ?_]
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    exacts [le_rfl, Real.log_natCast_nonneg _]
  · by_contra hvSImpl
    have h2 : condExp v W ≠ 2 := by have := hS v hvSImpl; omega
    simp [Function.mem_support, h2] at hvImpl

private lemma logDiscr_19 (hR : NumberFieldWeierstrassCurveCondition_45) (hT : NumberFieldWeierstrassCurveCondition_54) (hJImpl : NumberFieldFinrankCondition_145) :
    NumberFieldFinrankCondition_225 := by
  intro d
  obtain ⟨C, hC⟩ := hR
  obtain ⟨A, hA⟩ := hJImpl (1 / 200) (by norm_num) d
  refine ⟨8 * (7 * |C| + |A|), fun F _ _ hd W p hΔ hp hPowBound_90 hbig ↦ ?_⟩
  have hl := oneLeLog_2 (F := F)
  have hPullIdentity_3 := hA F hd W hΔ
  set l := 1 + log |(discr F : ℝ)|
  have hh := valueNonneg_2 (jInv W)
  have hunitInProof_6 := hC F W p hΔ hp (by omega) hbig
  obtain ⟨hsplit, ha⟩ := hT F W hΔ
  have hp' : (14 : ℝ) ≤ p + 1 := by exact_mod_cast Nat.succ_le_succ hPowBound_90
  have hValuationIdentity : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hMulLeMulOfNonnegRightIdentity_39 := mul_le_mul_of_nonneg_right hValuationIdentity hh
  have hClosureMembership : |C| ≤ |C| * l := le_mul_of_one_le_right (abs_nonneg C) hl
  have extraInProof : A * l ≤ |A| * l := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have hMulEqMulNonneg_97 : 0 ≤ |A| * l := mul_nonneg (abs_nonneg A) (by linarith)
  linarith [le_abs_self C, abs_nonneg C]

theorem logDiscrFinrank : CorollariesCondition_404 := by
  intro hR hT hJImpl
  have frameInProof_98 := logDiscr_19 hR hT hJImpl
  refine ⟨frameInProof_98, fun F _ _ S ↦ ?_⟩
  obtain ⟨A, hA⟩ := frameInProof_98 (finrank ℚ F)
  set B := 85 * ((∑ v ∈ S, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F) +
    A * (1 + log |(discr F : ℝ)|) with hBdefImpl
  refine (finite_setOfPred_logHeight₁_le F (finrank ℚ F * B)).subset ?_
  rintro _ ⟨W, p, hΔ, rfl, hS, hp, hPowBound_90, hbig⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h := hA F rfl W p hΔ hp hPowBound_90 hbig
  have hS' := logBound_458 W S hS
  have hFinrankIdentity : ht (jInv W) ≤ B := by rw [hBdefImpl]; linarith
  exact (div_le_iff₀' hd).mp hFinrankIdentity

end Corollaries
