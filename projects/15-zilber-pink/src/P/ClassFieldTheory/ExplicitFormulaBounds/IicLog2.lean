import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ExplicitFormulaBounds.CardValuationSubringCondition
import P.ClassFieldTheory.ExplicitFormulaBounds.AnalyticOrderNatAtCore
import P.ClassFieldTheory.ExplicitFormulaBounds.VonMangoldtArithmeticFunction
import P.ClassFieldTheory.ExplicitFormulaBounds.IicLeLog
import P.ClassFieldTheory.ExplicitFormulaBounds.IicBound

namespace DeductionImpl
namespace VonMangoldtArithmeticFunctionTheory

open Complex

private lemma valueNonneg_313 (l A M T : ℝ) (hl : 0 ≤ l) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hT : 10 ≤ T) : 0 ≤ factorialInProof_11 l A M T := by
  unfold factorialInProof_11
  have hL : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_le_four]
  have hq : 0 ≤ Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4 := by
    nlinarith [sq_nonneg (Real.log (2 * T) - 9 / 5)]
  have hr : 0 ≤ 1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2) := by
    have : 0 < 2 * T - 1 / 2 := by linarith
    have : 0 < 2 * T + 1 / 2 := by linarith
    positivity
  have injectiveNeSubmatrix : 0 ≤ l / 2 * Real.log (2 * T) +
      A * (Real.log (2 * T) ^ 2 / 4 - 9 / 10 * Real.log (2 * T) + 11 / 4) + 11 / 5 * M := by
    nlinarith [mul_nonneg hl hL, mul_nonneg hA hq]
  have logLeSubmodule : 0 ≤ l / 2 + 3 / 2 * M + 3 / 2 * A := by linarith
  have finitePlaceLeHeight : 0 ≤ l / 2 + M * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
      A * (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10) := by
    nlinarith [mul_nonneg hM hr, mul_nonneg hA (by linarith : 0 ≤ Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10)]
  have hp := Real.pi_pos
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) injectiveNeSubmatrix) (mul_nonneg (by positivity) logLeSubmodule))
    (mul_nonneg (by positivity) finitePlaceLeHeight)

private lemma iicIdentity_5 (bbImpl : ℕ → ℝ) (μ y h : ℝ) :
    ‖(∑ n ∈ Finset.Iic ⌊y + h⌋₊, ((bbImpl n : ℝ) : ℂ) * (((y + h : ℝ) : ℂ) - n) -
        ∑ n ∈ Finset.Iic ⌊y⌋₊, ((bbImpl n : ℝ) : ℂ) * ((y : ℂ) - n)) -
      (h : ℂ) * ((μ : ℝ) : ℂ) * ((y + h / 2 - 3 / 2 : ℝ) : ℂ)‖ =
    |(∑ n ∈ Finset.Iic ⌊y + h⌋₊, bbImpl n * (y + h - n) - ∑ n ∈ Finset.Iic ⌊y⌋₊, bbImpl n * (y - n)) -
      h * μ * (y + h / 2 - 3 / 2)| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  push_cast
  ring

theorem iicLog_4 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.DifferentiableExpCondition_3 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.CardValuationSubringCondition (fun s => ∏ j ∈ S, F j s)) (w : ι → ℂ) (ω : ℝ)
    (hw : ∀ j ∈ S, ‖w j‖ ≤ ω)
    (hpos : ∀ n : ℕ, 0 ≤ (∑ j ∈ S, w j * c j n).re ∧ (∑ j ∈ S, w j * c j n).im = 0)
    (hM : (∑ j ∈ S, w j * (m j : ℂ)).im = 0) (x : ℝ) (hx : 16 ≤ x) :
    |∑ n ∈ Finset.Iic ⌊x⌋₊, (∑ j ∈ S, w j * c j n).re - (∑ j ∈ S, w j * (m j : ℂ)).re * x| ≤
      ω * logInProof_50 (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) x := by
  rcases S.eq_empty_or_nonempty with hS | hNeInProof
  · subst hS
    simp [logInProof_50, factorialInProof_11]
  obtain ⟨j0Impl, hj0⟩ := hNeInProof
  have hω : 0 ≤ ω := le_trans (norm_nonneg _) (hw j0Impl hj0)
  have hx0 : 0 ≤ x := by linarith
  have hByIdentity_483 : 4 ≤ √x := by
    rw [show (4 : ℝ) = √16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0
  have hh : 0 < √x := by linarith
  have hx2Impl : 2 ≤ x - √x := by
    nlinarith [mul_nonneg (sub_nonneg.2 hByIdentity_483) (by linarith : (0 : ℝ) ≤ √x + 1)]
  have hxh : √x ≤ x := by linarith
  obtain ⟨bbImpl, hSpanUniv_3⟩ : ∃ bbImpl : ℕ → ℝ, bbImpl = fun n => (∑ j ∈ S, w j * c j n).re := ⟨_, rfl⟩
  have hbbImpl : ∀ n, 0 ≤ bbImpl n := fun n => by rw [hSpanUniv_3]; exact (hpos n).1
  have hc : ∀ n, ∑ j ∈ S, w j * c j n = ((bbImpl n : ℝ) : ℂ) := fun n => by
    apply Complex.ext
    · rw [Complex.ofReal_re, hSpanUniv_3]
    · rw [Complex.ofReal_im]; exact (hpos n).2
  obtain ⟨μ, fractionalIdeal_5⟩ : ∃ μ : ℝ, μ = (∑ j ∈ S, w j * (m j : ℂ)).re := ⟨_, rfl⟩
  have hNormBound_3 : ∑ j ∈ S, w j * (m j : ℂ) = ((μ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, fractionalIdeal_5]
    · rw [Complex.ofReal_im]; exact hM
  have hLeTransIdentity_61 : |μ| ≤ ω * ∑ j ∈ S, (m j : ℝ) := by
    rw [fractionalIdeal_5]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul]
    have : ‖((m j : ℕ) : ℂ)‖ = (m j : ℝ) := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (hw j hj) (Nat.cast_nonneg _)
  have hl : 0 ≤ ∑ j ∈ S, Real.log (Q j) := Finset.sum_nonneg fun j hj => by
    have := hF j hj
    unfold Core.DifferentiableExpCondition_3 at this
    exact Real.log_nonneg this.2.2.2.1
  have hA : 0 ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have hMaxEqMaxLe : 0 ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have coefficientNormInProof : (1 : ℝ) ≤ 2 * (√x + 1) := by linarith
  have hTuImpl : 2 * (x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have hSubmoduleLeH : 2 * (x - √x + √x) / √x ≤ 2 * (√x + 1) := by
    rw [div_le_iff₀ hh]; linarith
  have key := iicLeLog_2 S F c m a b Q hF hsym w ω hw x (√x) (2 * (√x + 1))
    (by linarith) hh coefficientNormInProof hTuImpl
  simp only [hc, hNormBound_3] at key
  rw [iicIdentity_5] at key
  have key2Impl := iicLeLog_2 S F c m a b Q hF hsym w ω hw (x - √x) (√x) (2 * (√x + 1))
    hx2Impl hh coefficientNormInProof hSubmoduleLeH
  simp only [hc, hNormBound_3] at key2Impl
  rw [iicIdentity_5] at key2Impl
  have hxx : x - √x + √x = x := by ring
  rw [hxx] at key2Impl
  have hupImpl := iicBound_4 bbImpl hbbImpl x (√x) hx0 hh
  have hlo := iicBound_3 bbImpl hbbImpl x (√x) hh hxh
  have hg : ∀ n, (∑ j ∈ S, w j * c j n).re = bbImpl n := fun n => by rw [hSpanUniv_3]
  simp only [hg, ← fractionalIdeal_5]
  set l := ∑ j ∈ S, Real.log (Q j) with starInProof_9
  set A := ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) with hAEqAdd
  set M := ∑ j ∈ S, (m j : ℝ) with hMdefImpl
  set Z := factorialInProof_11 l A M (2 * (√x + 1)) with spaceInProof_38
  set ψ := ∑ n ∈ Finset.Iic ⌊x⌋₊, bbImpl n with hDerivativeEqPow
  have hZImpl : 0 ≤ Z := valueNonneg_313 l A M _ hl hA hMaxEqMaxLe (by linarith)
  have hs2Impl : √x ≤ √(x + √x) := Real.sqrt_le_sqrt (by linarith)
  have differentiableOnEqExp : Real.log x ≤ Real.log (x + √x) := Real.log_le_log (by linarith) (by linarith)
  set Bp := √(x + √x) * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log (x + √x) + 1) +
    A * (Real.log (x + √x) + 3 / 2) with hBLtP
  have hMatrixBound_2 : √x * Z + 4 * (l + 3 * A + 3 * M) + M * (Real.log x + 1) +
      A * (Real.log x + 3 / 2) ≤ Bp := by
    nlinarith [mul_le_mul_of_nonneg_right hs2Impl hZImpl, mul_le_mul_of_nonneg_left differentiableOnEqExp hMaxEqMaxLe,
      mul_le_mul_of_nonneg_left differentiableOnEqExp hA]
  have hMulEqMulLeMulOfNonnegLeft_8 := mul_le_mul_of_nonneg_left hMatrixBound_2 hω
  have k1Impl := abs_le.mp key
  have k2Impl := abs_le.mp key2Impl
  have hU : ψ ≤ μ * (x + √x / 2 - 3 / 2) + ω * Bp := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [k1Impl.2, hupImpl]
  have hL : μ * (x - √x + √x / 2 - 3 / 2) - ω * (√x * Z + 4 * (l + 3 * A + 3 * M) +
      M * (Real.log x + 1) + A * (Real.log x + 3 / 2)) ≤ ψ := by
    refine le_of_mul_le_mul_left ?_ hh
    linarith [k2Impl.1, hlo]
  have hEvalIffNeMulNeZero : μ ≤ ω * M := (le_abs_self μ).trans hLeTransIdentity_61
  have hm1 := mul_le_mul_of_nonneg_right hEvalIffNeMulNeZero (by linarith : (0 : ℝ) ≤ √x / 2 + 3 / 2)
  have hm2Impl := mul_le_mul_of_nonneg_right hEvalIffNeMulNeZero (by linarith : (0 : ℝ) ≤ √x / 2 - 3 / 2)
  have hMulEqMulNonneg_22 : 0 ≤ ω * M := mul_nonneg hω hMaxEqMaxLe
  have hP : Bp + M * (√x / 2 + 3 / 2) ≤ logInProof_50 l A M x := by
    unfold logInProof_50
    rw [← spaceInProof_38]
    linarith
  have hP' := mul_le_mul_of_nonneg_left hP hω
  rw [abs_le]
  constructor
  · linarith [hL, hm1, hMulEqMulLeMulOfNonnegLeft_8, hP']
  · linarith [hU, hm2Impl, hMulEqMulNonneg_22, hP']

end VonMangoldtArithmeticFunctionTheory
end DeductionImpl
