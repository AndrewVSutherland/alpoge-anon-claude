import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.CoeffEqOne

namespace DeductionImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace InfinitePlaceIsDedekindDomainTheory

theorem mvPolynomialLeExp (hFE : NumberFieldDifferentiableCondition_2) (hO : NumberFieldDifferentiableCondition_4) (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ s : ℂ, ‖mvPolynomialInProof_38 hFE K s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ)) := by
  set D : ℝ := |(discr K : ℝ)| with denInProof_12
  have hD1 : (1 : ℝ) ≤ D := by
    rw [denInProof_12, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le one_pos hD1
  have ha : ((D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  set ℓ : ℝ := Real.log D with hℓ
  have hValueNonneg_25 : 0 ≤ ℓ := Real.log_nonneg hD1
  set mvPolynomialInProof_1018 : ℂ → ℂ := fun s => ((D : ℝ) : ℂ) ^ (-(s / 2)) * mvPolynomialInProof_38 hFE K s with stepCondition_30
  have hdiff : Differentiable ℂ mvPolynomialInProof_1018 := by
    intro s
    refine DifferentiableAt.mul ?_ (differentiableMvPolynomial hFE K s)
    exact DifferentiableAt.const_cpow ((differentiableAt_id.div_const 2).neg) (Or.inl ha)
  have hmul : ∀ s : ℂ, ((D : ℝ) : ℂ) ^ (-(s / 2)) * ((D : ℝ) : ℂ) ^ (s / 2) = 1 := by
    intro s
    rw [Complex.cpow_neg]
    refine inv_mul_cancel₀ ?_
    rw [Complex.cpow_def_of_ne_zero ha]
    exact Complex.exp_ne_zero _
  have heq : ∀ s : ℂ, 1 < s.re →
      mvPolynomialInProof_1018 s = s * (s - 1) * (NumberFieldToFunIdealModulusData.ackMembership K).gammaNrRealPlaces s * (NumberFieldToFunIdealModulusData.ackMembership K).lSeriesCoeff s := by
    intro s hs
    simp only [stepCondition_30]
    rw [mvPolynomialEqDiscr hFE K hs, NumberFieldToFunIdealModulusData.ackMembershipEqGamma, NumberFieldToFunIdealModulusData.ackMembershipEqDedekindZeta]
    have h1 := hmul s
    calc ((D : ℝ) : ℂ) ^ (-(s / 2)) * (s * (s - 1) * ((D : ℝ) : ℂ) ^ (s / 2) *
          Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s)
        = (((D : ℝ) : ℂ) ^ (-(s / 2)) * ((D : ℝ) : ℂ) ^ (s / 2)) * (s * (s - 1) *
          (Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K) * dedekindZeta K s) := by
          ring
      _ = _ := by rw [h1, one_mul]
  obtain ⟨C₀, hC₀⟩ := hO K (NumberFieldToFunIdealModulusData.ackMembership K) mvPolynomialInProof_1018 hdiff heq
  set C₁ : ℝ := max C₀ 1 with hC₁
  have hLeMaxRightIdentity_8 : (1 : ℝ) ≤ C₁ := le_max_right _ _
  have hTransLeIdentity : (0 : ℝ) ≤ C₁ := zero_le_one.trans hLeMaxRightIdentity_8
  have hb₁ : ∀ s : ℂ, ‖mvPolynomialInProof_1018 s‖ ≤ C₁ * Real.exp (C₁ * ‖s‖ ^ (3 / 2 : ℝ)) := by
    intro s
    have ht : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg s) _
    calc ‖mvPolynomialInProof_1018 s‖ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ (3 / 2 : ℝ)) := hC₀ s
      _ ≤ C₁ * Real.exp (C₀ * ‖s‖ ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ C₁ * Real.exp (C₁ * ‖s‖ ^ (3 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hTransLeIdentity
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)
  refine ⟨C₁ * Real.exp ℓ + C₁ + ℓ, fun s => ?_⟩
  set t : ℝ := ‖s‖ ^ (3 / 2 : ℝ) with htdef
  have ht : 0 ≤ t := Real.rpow_nonneg (norm_nonneg s) _
  have hst : ‖s‖ ≤ 1 + t := by
    rcases le_total ‖s‖ 1 with h | h
    · linarith
    · have : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h (by norm_num)
      rw [Real.rpow_one] at this
      linarith
  have hreImpl : (s / 2).re ≤ 1 + t := by
    have h1 : s.re ≤ ‖s‖ := Complex.re_le_norm s
    have h2 : (s / 2).re = s.re / 2 := by simp
    rw [h2]
    have := norm_nonneg s
    linarith
  have hsplit : mvPolynomialInProof_38 hFE K s = ((D : ℝ) : ℂ) ^ (s / 2) * mvPolynomialInProof_1018 s := by
    simp only [stepCondition_30]
    rw [← mul_assoc, mul_comm (((D : ℝ) : ℂ) ^ (s / 2)), hmul s, one_mul]
  have hpowImpl : ‖((D : ℝ) : ℂ) ^ (s / 2)‖ ≤ Real.exp ℓ * Real.exp (ℓ * t) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hD0, Real.rpow_def_of_pos hD0, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [← hℓ]
    nlinarith
  have hE0 : 0 ≤ C₁ * Real.exp ℓ := mul_nonneg hTransLeIdentity (Real.exp_pos _).le
  rw [hsplit, norm_mul]
  calc ‖((D : ℝ) : ℂ) ^ (s / 2)‖ * ‖mvPolynomialInProof_1018 s‖
      ≤ (Real.exp ℓ * Real.exp (ℓ * t)) * (C₁ * Real.exp (C₁ * t)) :=
        mul_le_mul hpowImpl (hb₁ s) (norm_nonneg _) (by positivity)
    _ = (C₁ * Real.exp ℓ) * Real.exp ((ℓ + C₁) * t) := by
        rw [add_mul, Real.exp_add]; ring
    _ ≤ (C₁ * Real.exp ℓ + C₁ + ℓ) * Real.exp ((C₁ * Real.exp ℓ + C₁ + ℓ) * t) := by
        refine mul_le_mul (by linarith) ?_ (Real.exp_pos _).le (by linarith)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht)

end InfinitePlaceIsDedekindDomainTheory

end DeductionImpl
