import Mathlib
import P.MumfordTateHeights.ThetaFunctions.DualAddSubgroup
set_option autoImplicit false

namespace ThetaFunctions

private lemma normEqExp (x : ℝ) : ‖eeImpl x‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [eeImpl, h, Complex.norm_exp_ofReal_mul_I]

private lemma subringBound_20 {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (y : ι → ℝ)
    {f : (ι → ℝ) → ℂ} {β : ℝ} (hb : ∀ x, ‖f x‖ ≤ β) (p : ι → ℝ) : ‖subringInProof_7 E y f p‖ ≤ β := by
  rw [subringInProof_7, norm_mul, normEqExp, one_mul]
  exact hb _

private lemma integralBoundIdentity_5 {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) (t : ℝ)
    (w : ι → ℝ) : integralBound J (t : ℂ) w = t • w := by
  simp [integralBound]

theorem submoduleMatrix_140 : submoduleMatrix_4 → BallEncardCondition := by
  intro hA2 ι _ _ E J f β q w hf hb hs hz t
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => subringInProof_7 E (q + (⌊t⌋ : ℝ) • w) f (integralBound J z w) *
      Complex.exp ((Real.pi * ‖z‖ ^ 2 * detIdentity E J w / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have finiteDimensionalInProof_43 : Differentiable ℂ F := hF ▸ hf.existsNeZeroInjective (q + (⌊t⌋ : ℝ) • w) w
  have modelInProof_49 : ∀ z, ‖F z‖ ≤ β * Real.exp (Real.pi * ‖z‖ ^ 2 * detIdentity E J w / 2) := by
    intro z
    rw [hF, norm_mul, Complex.norm_exp_ofReal]
    exact mul_le_mul_of_nonneg_right (subringBound_20 E _ hb _) (Real.exp_pos _).le
  have hF0 : ∀ j : ℤ, F j = 0 := by
    intro j
    have hc : integralBound J ((j : ℤ) : ℂ) w = (j : ℝ) • w := by
      rw [← integralBoundIdentity_5 J (j : ℝ) w]; norm_cast
    have hp : (j : ℝ) • w + (q + (⌊t⌋ : ℝ) • w) = q + (((j + ⌊t⌋ : ℤ) : ℝ)) • w := by
      push_cast; rw [add_smul]; abel
    rw [hF]
    simp only [hc, subringInProof_7, hp, hz, mul_zero, zero_mul]
  have key := hA2 F β (detIdentity E J w) hs finiteDimensionalInProof_43 modelInProof_49 hF0 (Int.fract t) (Int.fract_nonneg t)
    (Int.fract_lt_one t).le
  have hFtImpl : ‖F ((Int.fract t : ℝ) : ℂ)‖ =
      ‖f (q + t • w)‖ * Real.exp (Real.pi * Int.fract t ^ 2 * detIdentity E J w / 2) := by
    have hp : Int.fract t • w + (q + (⌊t⌋ : ℝ) • w) = q + t • w := by
      rw [add_left_comm, ← add_smul, Int.fract_add_floor]
    rw [hF]
    simp only [integralBoundIdentity_5, subringInProof_7, hp, norm_mul, normEqExp, one_mul, Complex.norm_exp_ofReal,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hFtImpl] at key
  exact le_of_mul_le_mul_right key (Real.exp_pos _)

end ThetaFunctions
