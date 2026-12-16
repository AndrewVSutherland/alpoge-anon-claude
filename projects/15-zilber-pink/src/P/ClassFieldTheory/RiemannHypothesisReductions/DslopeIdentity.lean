import Mathlib
import P.ClassFieldTheory.RiemannHypothesisReductions.Dslope

namespace DeductionImpl

namespace SchemeSettingImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable (hFE : NumberFieldDifferentiableCondition_2) (K : Type) [Field K] [NumberField K]

theorem differentiableInProof_22 : Differentiable ℂ (mvPolynomialDiscr hFE K) := by
  unfold mvPolynomialDiscr
  have hd : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    have := NumberField.discr_ne_zero K
    exact_mod_cast (abs_pos.mpr (by exact_mod_cast this : (discr K : ℝ) ≠ 0)).ne'
  refine (((InfinitePlaceIsDedekindDomainTheory.differentiableMvPolynomial hFE K).mul ?_).mul
    (differentiable_Gammaℝ_inv.pow _)).mul (differentiable_Gammaℂ_inv.pow _)
  intro s
  exact ((differentiable_id.neg.div_const (2 : ℂ)) s).const_cpow (Or.inl hd)

theorem valueEqZero_1234 : mvPolynomialDiscr hFE K 0 = 0 := by
  unfold mvPolynomialDiscr
  have h1 : Gammaℝ 0 = 0 := by simp [Gammaℝ_def, Complex.Gamma_zero]
  have h2 : Gammaℂ 0 = 0 := by simp [Gammaℂ_def, Complex.Gamma_zero]
  rw [h1, h2, inv_zero]
  have hr := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hr1 : nrRealPlaces K = 0
  · have hr2Impl : nrComplexPlaces K ≠ 0 := by omega
    rw [zero_pow hr2Impl, mul_zero]
  · rw [zero_pow hr1, mul_zero, zero_mul]

theorem differentiableDslope : Differentiable ℂ (dslopeInProof hFE K) := by
  unfold dslopeInProof
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    (differentiableInProof_22 hFE K).differentiableOn

theorem dslopeIdentity {s : ℂ} (hs : s ≠ 0) : dslopeInProof hFE K s = mvPolynomialDiscr hFE K s / s := by
  unfold dslopeInProof
  rw [dslope_of_ne _ hs, slope_def_field, valueEqZero_1234, sub_zero, sub_zero]

end SchemeSettingImpl

end DeductionImpl
