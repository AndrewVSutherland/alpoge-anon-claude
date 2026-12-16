module

public import P.ArtinLFunctions.GaloisRepresentations.RegularizedArtinGRH
public import P.ArtinLFunctions.ArtinHolomorphy.Coeff
public import P.ClassFieldTheory.RiemannHypothesisReductions.HasZeroFreeRegularizedZetaContinuation
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition

open NumberField NumberField.InfinitePlace Complex Filter Topology

namespace GammaZeroMulGammaTheory

variable (K : Type) [Field K] [NumberField K]

theorem discrNeZero_2 : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
  rw [ofReal_ne_zero, abs_ne_zero]
  exact_mod_cast discr_ne_zero K

noncomputable def discrGamma (s : ℂ) : ℂ :=
  ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) * (Gammaℝ s)⁻¹ ^ nrRealPlaces K *
    (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

theorem differentiableDiscrGamma : Differentiable ℂ (discrGamma K) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2))) s :=
    ((differentiableAt_id.div_const 2).neg).const_cpow (Or.inl (discrNeZero_2 K))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℝ s)⁻¹ ^ nrRealPlaces K) s :=
    (differentiable_Gammaℝ_inv s).pow _
  have h3 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) s :=
    (differentiable_Gammaℂ_inv s).pow _
  exact (h1.mul h2).mul h3

theorem discrGammaEqZero : discrGamma K 0 = 0 := by
  have h := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hR : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
  have hC : Gammaℂ 0 = 0 := by rw [Gammaℂ_def, Complex.Gamma_zero, mul_zero]
  unfold discrGamma
  rw [hR, hC, inv_zero]
  rcases Nat.eq_zero_or_pos (nrRealPlaces K) with h0 | h0
  · have hc : 0 < nrComplexPlaces K := by omega
    rw [zero_pow hc.ne', mul_zero]
  · rw [zero_pow h0.ne', mul_zero, zero_mul]

theorem gammaNeZero {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)
    (Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith))

theorem discrGammaNeZero {s : ℂ} (hs : 0 < s.re) : discrGamma K s ≠ 0 := by
  have hD : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => discrNeZero_2 K h.1
  unfold discrGamma
  exact mul_ne_zero (mul_ne_zero hD (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))))
    (pow_ne_zero _ (inv_ne_zero (gammaNeZero hs)))

end GammaZeroMulGammaTheory

open GammaZeroMulGammaTheory

theorem extendedRiemannHypothesis (hZImpl : NumberFieldDifferentiableCondition_2) (nhdsInProof : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf) : NumberFieldDifferentiableCondition_3 := by
  intro K _ _
  obtain ⟨ξ, differentiableInProof_28, hAlgOfSizeGt, hξ⟩ := hZImpl K
  obtain ⟨W, hWEqPolynomial, hWeq, hWne⟩ := nhdsInProof K
  set H : ℂ → ℂ := fun s => ξ s * discrGamma K s with hH
  have differentiableOnBall_4 : Differentiable ℂ H := differentiableInProof_28.mul (differentiableDiscrGamma K)
  have hH0 : H 0 = 0 := by simp [hH, discrGammaEqZero]
  have hZs : ∀ s : ℂ, s ≠ 0 → dslope H 0 s = H s / s := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field, hH0, sub_zero, sub_zero]
  have hZIdentity : Differentiable ℂ (dslope H 0) :=
    differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 differentiableOnBall_4.differentiableOn)
  have hreImpl : ∀ s : ℂ, 1 < s.re → dslope H 0 s = (s - 1) * dedekindZeta K s := by
    intro s hs
    have hs0Impl : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs0Impl
    have hDs : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => discrNeZero_2 K h.1
    have hR := Gammaℝ_ne_zero_of_re_pos hs0Impl
    have hC := gammaNeZero hs0Impl
    rw [hZs s hs0, hH]
    simp only
    rw [hξ s hs]
    unfold discrGamma
    rw [cpow_neg, inv_pow, inv_pow]
    field_simp
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have hWa : AnalyticOnNhd ℂ W {s : ℂ | 1 / 2 < s.re} := hWEqPolynomial.analyticOnNhd hU
  have hAlgebraMapEqBy : AnalyticOnNhd ℂ (dslope H 0) {s : ℂ | 1 / 2 < s.re} :=
    hZIdentity.differentiableOn.analyticOnNhd hU
  have logHeightLeFinrank : dslope H 0 =ᶠ[𝓝 (2 : ℂ)] W := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    rw [hreImpl s hs, hWeq s hs]
  have heq : Set.EqOn (dslope H 0) W {s : ℂ | 1 / 2 < s.re} :=
    hAlgebraMapEqBy.eqOn_of_preconnected_of_eventuallyEq hWa (convex_halfSpace_re_gt (1 / 2)).isPreconnected
      (show (1 / 2 : ℝ) < (2 : ℂ).re by norm_num) logHeightLeFinrank
  have hNeInProof : ∀ s : ℂ, 1 / 2 < s.re → dslope H 0 s ≠ 0 := fun s hs => by
    rw [heq hs]
    exact hWne s hs
  have hrefl : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → dslope H 0 s = 0 →
      dslope H 0 (1 - s) = 0 := by
    intro s hs hs' h
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have h1s : 1 - s ≠ 0 := by
      intro h'
      have := congrArg Complex.re h'
      rw [sub_re, one_re, zero_re] at this
      linarith
    rw [hZs s hs0, div_eq_zero_iff] at h
    have hValueNeZero_17 : ξ s = 0 := by
      rcases h with h | h
      · exact (mul_eq_zero.1 h).resolve_right (discrGammaNeZero K hs)
      · exact absurd h hs0
    rw [hZs _ h1s]
    simp [hH, hAlgOfSizeGt, hValueNeZero_17]
  refine ⟨dslope H 0, hZIdentity, hreImpl, ?_⟩
  intro s hs h0
  rcases lt_trichotomy s.re (1 / 2) with hlt | hmid | hgt
  · exact absurd (hrefl s hs hlt h0) (hNeInProof (1 - s) (by rw [sub_re, one_re]; linarith))
  · exact hmid
  · exact absurd h0 (hNeInProof s hgt)

end ArtinLSeries.FiniteDimensionalSubalgebraCondition
