import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition

namespace DeductionImpl.InfinitePlaceIsMaximalTheory

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma differentiableGt_6 (c : NumberFieldToFunIdealModulusData K) :
    Differentiable ℂ (fun s => (c.gammaNrRealPlaces s)⁻¹) := by
  have hfunImpl : (fun s => (c.gammaNrRealPlaces s)⁻¹) = fun s =>
      (Gammaℝ s)⁻¹ ^ (nrRealPlaces K - c.infinitePlaceIsReal.card) * (Gammaℝ (s + 1))⁻¹ ^ c.infinitePlaceIsReal.card *
        (Gammaℂ s)⁻¹ ^ nrComplexPlaces K := by
    funext s
    simp only [NumberFieldToFunIdealModulusData.gammaNrRealPlaces, mul_inv, inv_pow]
  rw [hfunImpl]
  have h1 : Differentiable ℂ (fun s : ℂ => (Gammaℝ (s + 1))⁻¹) :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

private lemma valueNeZero_245 (c : NumberFieldToFunIdealModulusData K) (s : ℂ)
    (hs : 0 < s.re) : c.gammaNrRealPlaces s ≠ 0 := by
  have h1 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs
  have h2 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have h3 : Gammaℂ s ≠ 0 := by
    rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero h1 h2
  unfold NumberFieldToFunIdealModulusData.gammaNrRealPlaces
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)

open scoped Classical in
theorem differentiableNeValuationIdentity (hhk : NumberFieldDifferentiableCondition) (c : NumberFieldToFunIdealModulusData K) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → f s = (if c.CharZeroSchemeCondition then s - 1 else 1) * c.lSeriesCoeff s := by
  obtain ⟨⟨ξ, differentiableInProof_28, hξ, hGamma_4⟩, ⟨f₀, hGamma_6, hGamma_5, -⟩⟩ := hhk K c
  by_cases hc : c.CharZeroSchemeCondition
  · refine ⟨f₀, hGamma_6, fun s hs => ?_⟩
    simp only [hc, ↓reduceIte]
    exact hGamma_5 s hs
  · obtain ⟨hValueEqZero_25, hValueNeZero_17⟩ := hGamma_4 hc
    set g : ℂ → ℂ := fun s => (c.gammaNrRealPlaces s)⁻¹ with finitePlaceLog_9
    have hgd : Differentiable ℂ g := differentiableGt_6 c
    set h : ℂ → ℂ := fun s => ξ s * g s with hHEqSum
    have hNatDegreeEqPolynomial : Differentiable ℂ h := differentiableInProof_28.mul hgd
    have listHeightLog : h 0 = 0 := by simp [hHEqSum, hValueNeZero_17]
    have hh1Impl : h 1 = 0 := by simp [hHEqSum, hValueEqZero_25]
    set u : ℂ → ℂ := dslope h 0 with starProjectionInProof
    have hud : Differentiable ℂ u := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).2 hNatDegreeEqPolynomial.differentiableOn
    have hUEqTwo : ∀ s, s * u s = h s := by
      intro s
      have := sub_smul_dslope_of_zero listHeightLog s
      simpa [smul_eq_mul] using this
    have hu1 : u 1 = 0 := by
      rw [starProjectionInProof, dslope_of_ne _ one_ne_zero, slope_def_field, hh1Impl, listHeightLog]
      simp
    refine ⟨dslope u 1, ?_, ?_⟩
    · rw [← differentiableOn_univ]
      exact (differentiableOn_dslope Filter.univ_mem).2 hud.differentiableOn
    · intro s hs
      simp only [hc, ↓reduceIte, one_mul]
      have hΛ : (s - 1) * dslope u 1 s = u s := by
        have := sub_smul_dslope_of_zero hu1 s
        simpa [smul_eq_mul] using this
      have hs0 : s ≠ 0 := by
        intro h0; rw [h0] at hs; simp at hs; linarith
      have hs1 : s - 1 ≠ 0 := by
        intro h1
        have : s = 1 := sub_eq_zero.1 h1
        rw [this] at hs; simp at hs
      have hgf : c.gammaNrRealPlaces s * g s = 1 :=
        mul_inv_cancel₀ (valueNeZero_245 c s (by linarith))
      have key : s * (s - 1) * dslope u 1 s = s * (s - 1) * c.lSeriesCoeff s := by
        calc s * (s - 1) * dslope u 1 s = s * u s := by rw [← hΛ]; ring
          _ = h s := hUEqTwo s
          _ = ξ s * g s := rfl
          _ = s * (s - 1) * c.lSeriesCoeff s * (c.gammaNrRealPlaces     s * g s) := by rw [hξ s hs]; ring
          _ = s * (s - 1) * c.lSeriesCoeff s := by rw [hgf, mul_one]
      exact mul_left_cancel₀ (mul_ne_zero hs0 hs1) key

end

end DeductionImpl.InfinitePlaceIsMaximalTheory
