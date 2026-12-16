import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.CoreMvPolynomial
import P.ClassFieldTheory.ExplicitFormulaBounds.CardValuationSubringCondition

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

private lemma coreGtPow (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q A : ℝ)
    (hF : Core.DifferentiableExpCondition_3 F c m a b Q) (hA : 0 < A) (hOneLeMul_3 : 1 ≤ Q * A) :
    Core.DifferentiableExpCondition_3 (fun s => F s * ((A : ℝ) : ℂ) ^ (s / 2)) c m a b (Q * A) := by
  obtain ⟨hdiff, ⟨C, hC⟩, hzeroImpl, hQ, hcoefImpl, differentiableOnEqExp⟩ := hF
  have hE : ∀ s : ℂ, ((A : ℝ) : ℂ) ^ (s / 2) = Complex.exp ((Real.log A : ℂ) * (s / 2)) := by
    intro s
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hA.ne'), Complex.ofReal_log hA.le]
  have hfunImpl : (fun s => F s * ((A : ℝ) : ℂ) ^ (s / 2)) =
      (fun s => F s * Complex.exp ((Real.log A : ℂ) * (s / 2))) := by
    funext s; rw [hE]
  rw [hfunImpl]
  have detFinThree_13 : ∀ x : ℂ, HasDerivAt (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2)))
      (Complex.exp ((Real.log A : ℂ) * (x / 2)) * ((Real.log A : ℂ) * (1 / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℂ => (Real.log A : ℂ) * (s / 2)) ((Real.log A : ℂ) * (1 / 2)) x :=
      ((hasDerivAt_id x).div_const 2).const_mul _
    exact h1.cexp
  have hDifferentiableIdentity_7 : Differentiable ℂ (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) :=
    fun x => (detFinThree_13 x).differentiableAt
  have hC0Impl : 0 ≤ C := by
    have h := hC 0
    have h2 : 0 ≤ C * Real.exp (C * ‖(0 : ℂ)‖ ^ (3 / 2 : ℝ)) := le_trans (norm_nonneg _) h
    exact nonneg_of_mul_nonneg_left h2 (Real.exp_pos _)
  refine ⟨hdiff.mul hDifferentiableIdentity_7, ?_, ?_, hOneLeMul_3, hcoefImpl, ?_⟩
  · set L := |Real.log A| with hLdef
    have hL0Impl : 0 ≤ L := abs_nonneg _
    refine ⟨(C + L + 1) * Real.exp L, fun s => ?_⟩
    set t := ‖s‖ ^ (3 / 2 : ℝ) with htdef
    have ht0Impl : 0 ≤ t := Real.rpow_nonneg (norm_nonneg _) _
    have hst : ‖s‖ ≤ 1 + t := by
      rcases le_or_gt ‖s‖ 1 with h | h
      · linarith
      · have : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
        rw [Real.rpow_one] at this
        linarith
    have hAddBound_21 : ‖Complex.exp ((Real.log A : ℂ) * (s / 2))‖ ≤ Real.exp L * Real.exp (L * t) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hreImpl : ((Real.log A : ℂ) * (s / 2)).re = Real.log A * (s.re / 2) := by
        simp [Complex.mul_re, Complex.div_re]
      rw [hreImpl]
      have h1 : Real.log A * (s.re / 2) ≤ L * ‖s‖ := by
        have h2 : |Real.log A * (s.re / 2)| ≤ L * ‖s‖ := by
          rw [abs_mul, hLdef]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_div]
          have := Complex.abs_re_le_norm s
          have memComplSingletonIff_2 : |(2 : ℝ)| = 2 := by norm_num
          rw [memComplSingletonIff_2]
          linarith [norm_nonneg s]
        exact le_trans (le_abs_self _) h2
      have h3 : L * ‖s‖ ≤ L * (1 + t) := mul_le_mul_of_nonneg_left hst hL0Impl
      nlinarith
    have hFn := hC s
    rw [norm_mul]
    have hExpEqIdeal : 1 ≤ Real.exp L := Real.one_le_exp hL0Impl
    have hK1 : C ≤ (C + L + 1) * Real.exp L := by nlinarith
    have hK2 : C + L ≤ (C + L + 1) * Real.exp L := by nlinarith
    calc ‖F s‖ * ‖Complex.exp ((Real.log A : ℂ) * (s / 2))‖
        ≤ (C * Real.exp (C * t)) * (Real.exp L * Real.exp (L * t)) :=
          mul_le_mul hFn hAddBound_21 (norm_nonneg _) (mul_nonneg hC0Impl (Real.exp_pos _).le)
      _ = (C * Real.exp L) * Real.exp ((C + L) * t) := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ ((C + L + 1) * Real.exp L) * Real.exp (((C + L + 1) * Real.exp L) * t) := by
          apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
          · exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK2 ht0Impl)
  · intro s hs
    apply hzeroImpl s
    rcases mul_eq_zero.mp hs with h | h
    · exact h
    · exact absurd h (Complex.exp_ne_zero _)
  · intro s hs
    have hFs : F s ≠ 0 := by
      intro h
      have := hzeroImpl s h
      linarith
    have hExpIdentity_104 : (fun s => F s * Complex.exp ((Real.log A : ℂ) * (s / 2))) =
        F * (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) := rfl
    rw [hExpIdentity_104, logDeriv_mul (f := F) (g := fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) s hFs
      (Complex.exp_ne_zero _) (hdiff s) (hDifferentiableIdentity_7 s), differentiableOnEqExp s hs, logDeriv_apply, (detFinThree_13 s).deriv]
    have hAevalGtElim : Q ≠ 0 := by linarith
    unfold Core.logLogDeriv
    rw [Real.log_mul hAevalGtElim hA.ne']
    field_simp [Complex.exp_ne_zero]
    push_cast
    ring

theorem coreGtMvPolynomial (hL : NumberFieldDifferentiableCondition_3) (hFE : NumberFieldDifferentiableCondition_2) (hO : NumberFieldDifferentiableCondition_4) (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] :
    Core.DifferentiableExpCondition_3
      (fun s => InfinitePlaceIsDedekindDomainTheory.mvPolynomialInProof_38 hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2))
      (fun n => (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n : ℂ)) 1 (nrRealPlaces K + nrComplexPlaces K)
      (nrComplexPlaces K) |(discr L : ℝ)| := by
  have hK0 : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have hL0Impl : (discr L : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero L
  have hCoefficientNormEqMulPos : 0 < |(discr K : ℝ)| := abs_pos.mpr hK0
  have hAbsPosIdentity : 0 < |(discr L : ℝ)| := abs_pos.mpr hL0Impl
  have hOneLeMul_3 : |(discr K : ℝ)| * (|(discr L : ℝ)| / |(discr K : ℝ)|) = |(discr L : ℝ)| := by
    field_simp
  have hL1Impl : 1 ≤ |(discr L : ℝ)| := by
    have h : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h2 : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := by push_cast; rfl
    rw [← h2]; exact_mod_cast h
  have key := coreGtPow _ _ _ _ _ _ _
    (InfinitePlaceIsDedekindDomainTheory.coreMvPolynomial hL hFE hO K) (div_pos hAbsPosIdentity hCoefficientNormEqMulPos) (by rw [hOneLeMul_3]; exact hL1Impl)
  rw [hOneLeMul_3] at key
  exact key

end

end IicPrimeCardCondition
end DeductionImpl
