import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses

namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

open Complex in
private lemma differentiableGt_6 {K : Type} [Field K] [NumberField K]
    (c : NumberFieldToFunIdealModulusData K) : Differentiable ℂ (fun s => (c.gammaNrRealPlaces s)⁻¹) := by
  have hfunImpl : (fun s => (c.gammaNrRealPlaces s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.infinitePlaceIsReal.card) * (Gammaℝ (s + 1))⁻¹ ^ c.infinitePlaceIsReal.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [NumberFieldToFunIdealModulusData.gammaNrRealPlaces, mul_inv, inv_pow]
  rw [hfunImpl]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

open Complex in
private lemma valueNeZero_245 {K : Type} [Field K] [NumberField K] (c : NumberFieldToFunIdealModulusData K)
    (s : ℂ) (hs : 0 < s.re) : c.gammaNrRealPlaces s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold NumberFieldToFunIdealModulusData.gammaNrRealPlaces
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

theorem normLeB_10 (hH : NumberFieldDifferentiableCondition) {K : Type} [Field K]
    [NumberField K] (c : NumberFieldToFunIdealModulusData K) (hc : ¬ c.CharZeroSchemeCondition) :
    ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 → ‖c.lSeriesCoeff s‖ ≤ B := by
  obtain ⟨⟨ξ, differentiableInProof_28, hξ, hGamma_4⟩, -⟩ := hH K c
  obtain ⟨hValueEqZero_25, -⟩ := hGamma_4 hc
  set g : ℂ → ℂ := fun s => (c.gammaNrRealPlaces s)⁻¹ with finitePlaceLog_9
  have hgd : Differentiable ℂ g := differentiableGt_6 c
  set h : ℂ → ℂ := fun s => ξ s * g s with hHEqSum
  have hNatDegreeEqPolynomial : Differentiable ℂ h := differentiableInProof_28.mul hgd
  have hh1Impl : h 1 = 0 := by simp [hHEqSum, hValueEqZero_25]
  set u : ℂ → ℂ := dslope h 1 with starProjectionInProof
  have hud : Differentiable ℂ u := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 hNatDegreeEqPolynomial.differentiableOn
  have hUEqTwo : ∀ s, (s - 1) * u s = h s := by
    intro s
    have := sub_smul_dslope_of_zero hh1Impl s
    simpa [smul_eq_mul] using this
  have hL : ∀ s : ℂ, 1 < s.re → s * c.lSeriesCoeff s = u s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      intro h1
      have : s = 1 := sub_eq_zero.1 h1
      rw [this] at hs; simp at hs
    have hgf : c.gammaNrRealPlaces s * g s = 1 :=
      mul_inv_cancel₀ (valueNeZero_245 c s (by linarith))
    have key : (s - 1) * (s * c.lSeriesCoeff s) = (s - 1) * u s := by
      calc (s - 1) * (s * c.lSeriesCoeff s)
          = s * (s - 1) * c.lSeriesCoeff s * (c.gammaNrRealPlaces s * g s) := by rw [hgf]; ring
        _ = ξ s * g s := by rw [hξ s hs]; ring
        _ = (s - 1) * u s := (hUEqTwo s).symm
    exact mul_left_cancel₀ hs1 key
  have hcont : ContinuousOn (fun t : ℝ => u (t : ℂ)) (Set.Icc 1 2) :=
    (hud.continuous.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨C, fun s hs1 hs2Impl => ?_⟩
  have hreImpl : 1 < (s : ℂ).re := by simpa using hs1
  have hmem : s ∈ Set.Icc (1 : ℝ) 2 := ⟨hs1.le, hs2Impl⟩
  have hb : ‖u (s : ℂ)‖ ≤ C := hC s hmem
  have heq := hL s hreImpl
  have hnorm : ‖(s : ℂ)‖ * ‖c.lSeriesCoeff s‖ = ‖u (s : ℂ)‖ := by
    rw [← norm_mul, heq]
  have hNormIdentity_48 : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [hNormIdentity_48] at hnorm
  have h0 : 0 ≤ ‖c.lSeriesCoeff s‖ := norm_nonneg _
  nlinarith

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
