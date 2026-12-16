module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.ArtinLSeriesCondition
public import P.ArtinLFunctions.ArtinLSeriesFactorization.PolynomialMvPolynomial
public import P.ArtinLFunctions.GaloisRepresentations.KeyHeightOneSpectrum
public import P.ArtinLFunctions.ArtinLSeriesFactorization.ExpIdentity
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition

open NumberField

private theorem hIdentity_13 {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    (H : Subgroup Gal(M/ℚ)) : ∃ F : IntermediateField ℚ M, subgroupGal F M = H := by
  refine ⟨IntermediateField.fixedField H, ?_⟩
  conv_rhs => rw [← IntermediateField.fixingSubgroup_fixedField H]
  ext σ
  change (∀ x : IntermediateField.fixedField H,
      σ (algebraMap (IntermediateField.fixedField H) M x) =
        algebraMap (IntermediateField.fixedField H) M x) ↔
    σ ∈ _root_.fixingSubgroup Gal(M/ℚ) ((IntermediateField.fixedField H : IntermediateField ℚ M) : Set M)
  rw [mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    exact h ⟨y, hy⟩
  · intro h x
    exact h x x.2

private theorem valueEqZero_1015 {K : Type} [Field K] [NumberField K] (c : NumberFieldToFunIdealModulusData K) {ξ f : ℂ → ℂ}
    (differentiableInProof_28 : Differentiable ℂ ξ)
    (hMulIdentity_24 : ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.gammaNrRealPlaces s * c.lSeriesCoeff s)
    (hValueEqZero_25 : ξ 1 = 0) (hfd : Differentiable ℂ f)
    (hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.lSeriesCoeff s) :
    f 1 = 0 := by
  have hGinv : Differentiable ℂ fun s => (c.gammaNrRealPlaces s)⁻¹ := by
    have h : (fun s => (c.gammaNrRealPlaces s)⁻¹) = fun s =>
        ((Complex.Gammaℝ s)⁻¹) ^ (NumberField.InfinitePlace.nrRealPlaces K - c.infinitePlaceIsReal.card) *
          ((Complex.Gammaℝ (s + 1))⁻¹) ^ c.infinitePlaceIsReal.card *
          ((Complex.Gammaℂ s)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces K := by
      funext s
      simp only [NumberFieldToFunIdealModulusData.gammaNrRealPlaces, mul_inv, inv_pow]
    rw [h]
    have h1 : Differentiable ℂ fun s : ℂ => (Complex.Gammaℝ (s + 1))⁻¹ :=
      Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
    exact ((Complex.differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul
      (Complex.differentiable_Gammaℂ_inv.pow _)
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set g : ℂ → ℂ := fun s => ξ s * (s⁻¹ * (c.gammaNrRealPlaces s)⁻¹) with hg
  have hgd : DifferentiableOn ℂ g U := by
    intro z hz
    have hz0Impl : z ≠ 0 := by
      rintro rfl
      simp [hU] at hz
    exact ((differentiableInProof_28 z).mul ((differentiableAt_id.inv hz0Impl).mul (hGinv z))).differentiableWithinAt
  have hV : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hfg : Set.EqOn f g U := by
    refine (hfd.differentiableOn.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      (hgd.analyticOnNhd hUo) (convex_halfSpace_re_gt 0).isPreconnected
      (show (2 : ℂ) ∈ U by simp [hU]) ?_
    filter_upwards [hV] with s hs
    have hs' : 1 < s.re := hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs'
    have hΓ : c.gammaNrRealPlaces s ≠ 0 := by
      simp only [NumberFieldToFunIdealModulusData.gammaNrRealPlaces]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)) (pow_ne_zero _ ?_)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
      · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
        exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
          (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
    rw [hfeq s hs']
    show (s - 1) * c.lSeriesCoeff s = ξ s * (s⁻¹ * (c.gammaNrRealPlaces s)⁻¹)
    rw [hMulIdentity_24 s hs', show s * (s - 1) * c.gammaNrRealPlaces s * c.lSeriesCoeff s * (s⁻¹ * (c.gammaNrRealPlaces s)⁻¹)
      = (s * s⁻¹) * (c.gammaNrRealPlaces s * (c.gammaNrRealPlaces s)⁻¹) * ((s - 1) * c.lSeriesCoeff s) by ring,
      mul_inv_cancel₀ hs0, mul_inv_cancel₀ hΓ, one_mul, one_mul]
  rw [hfg (show (1 : ℂ) ∈ U by simp [hU])]
  simp only [hg, hValueEqZero_25, zero_mul]

private theorem normBoundInProof_190 {f L : ℂ → ℂ} (hfd : Differentiable ℂ f) (hf1 : f 1 = 0)
    (hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * L s) {C B : ℝ}
    (hfb : ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, 1 < s.re → F s = L s) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖F s‖ ≤ C * (1 + ‖s‖) ^ B := by
  have finiteDimensionalInProof_43 : Differentiable ℂ (dslope f 1) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hfd.differentiableOn)
  have hvalImpl : ∀ s : ℂ, s ≠ 1 → dslope f 1 s = f s / (s - 1) := by
    intro s hs
    rw [dslope_of_ne f hs, slope_def_field, hf1, sub_zero]
  obtain ⟨M0, hM0Impl⟩ :=
    (isCompact_closedBall (1 : ℂ) 1).exists_bound_of_continuousOn finiteDimensionalInProof_43.continuous.continuousOn
  refine ⟨dslope f 1, finiteDimensionalInProof_43, fun s hs => ?_, max C 0 + max M0 0, max B 0, fun s hs => ?_⟩
  · have hs1 : s ≠ 1 := by
      rintro rfl
      simp at hs
    rw [hvalImpl s hs1, hfeq s hs]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)
  · have hx1 : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
    have hX : (1 : ℝ) ≤ (1 + ‖s‖) ^ max B 0 := Real.one_le_rpow hx1 (le_max_right B 0)
    have hXB : (1 + ‖s‖) ^ B ≤ (1 + ‖s‖) ^ max B 0 :=
      Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left B 0)
    have hpos : 0 ≤ (1 + ‖s‖) ^ B := Real.rpow_nonneg (by linarith) B
    have hC0Impl := le_max_right C 0
    have hM := le_max_right M0 0
    by_cases hd : ‖s - 1‖ ≤ 1
    · have hb := hM0Impl s (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hd)
      nlinarith [le_max_left M0 0, mul_nonneg hM (sub_nonneg.mpr hX),
        mul_nonneg hC0Impl (by linarith : (0 : ℝ) ≤ (1 + ‖s‖) ^ max B 0)]
    · push_neg at hd
      have hs1 : s ≠ 1 := by
        rintro rfl
        norm_num at hd
      have hb : ‖dslope f 1 s‖ ≤ ‖f s‖ := by
        rw [hvalImpl s hs1, norm_div]
        exact div_le_self (norm_nonneg _) hd.le
      have hf := hfb s hs
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left C 0) hpos,
        mul_le_mul_of_nonneg_left hXB hC0Impl,
        mul_nonneg hM (by linarith : (0 : ℝ) ≤ (1 + ‖s‖) ^ max B 0)]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem normBoundInProof_25 (hH : NumberFieldDifferentiableCondition) (hR : NumberFieldIsGaloisCondition) (H : Subgroup Gal(M/ℚ))
    (ψ : H →* ℂˣ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ artinLSeries_14 ψ * Complex.exp (artinLSeries_6 (artinLSeries_3 H ψ) s)) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖F s‖ ≤ C * (1 + ‖s‖) ^ B := by
  classical
  obtain ⟨subfieldInProof_4, rfl⟩ := hIdentity_13 H
  let e : Gal(M/subfieldInProof_4) →* subgroupGal subfieldInProof_4 M :=
    { toFun := fun σ => ⟨σ.restrictScalars ℚ, fun x => σ.commutes x⟩
      map_one' := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      map_mul' := fun _ _ => Subtype.ext (AlgEquiv.ext fun _ => rfl) }
  set ψ' : Gal(M/subfieldInProof_4) →* ℂˣ := ψ.comp e
  have he : ∀ h : subgroupGal subfieldInProof_4 M, e (galInProof_4 h) = h :=
    fun h => Subtype.ext (AlgEquiv.ext fun _ => rfl)
  have hind : artinLSeries_3 (subgroupGal subfieldInProof_4 M) ψ = subtypeToMonoidHom (subgroupGal subfieldInProof_4 M) (galInProof_3 fun g => (ψ' g : ℂ)) := by
    funext g
    unfold artinLSeries_3
    congr 1
  obtain ⟨c, hc, -⟩ := hR subfieldInProof_4 M ψ'
  have hrc : IdealIsMaximalCondition_2 ψ' c := hc
  have hL : ∀ s : ℂ, 1 < s.re →
      Complex.exp (artinLSeries_6 (artinLSeries_3 (subgroupGal subfieldInProof_4 M) ψ) s) = c.lSeriesCoeff s := by
    intro s hs
    rw [hind, GalIsDedekindDomainTheory.keyHeightOneSpectrum (fun g => (ψ' g : ℂ)) hs]
    exact GalIsDedekindDomainTheory.expIdentity_72 ψ' c hrc hs
  obtain ⟨⟨ξ, differentiableInProof_28, hMulIdentity_24, hValueNeZero_17⟩, f, hfd, hfeq, C, B, hfb⟩ := hH subfieldInProof_4 c
  by_cases hψ : ψ = 1
  · refine ⟨f, hfd, fun s hs => ?_, C, B, hfb⟩
    rw [hfeq s hs, hL s hs, artinLSeries_14, if_pos hψ, pow_one]
  · have hnp : ¬ c.CharZeroSchemeCondition := by
      intro hP
      apply hψ
      have h1 := oneIdentity_88 ψ' c hrc hP
      refine MonoidHom.ext fun h => ?_
      have h2 : ψ' (galInProof_4 h) = 1 := by rw [h1]; rfl
      rw [MonoidHom.one_apply, ← he h]
      exact h2
    have hf1 := valueEqZero_1015 c differentiableInProof_28 hMulIdentity_24 (hValueNeZero_17 hnp).1 hfd hfeq
    obtain ⟨F, finiteDimensionalInProof_43, hFeqImpl, C', B', modelInProof_49⟩ := normBoundInProof_190 hfd hf1 hfeq hfb
    refine ⟨F, finiteDimensionalInProof_43, fun s hs => ?_, C', B', modelInProof_49⟩
    rw [hFeqImpl s hs, hL s hs, artinLSeries_14, if_neg hψ, pow_zero, one_mul]

end ArtinLSeries.FiniteDimensionalSubalgebraCondition
