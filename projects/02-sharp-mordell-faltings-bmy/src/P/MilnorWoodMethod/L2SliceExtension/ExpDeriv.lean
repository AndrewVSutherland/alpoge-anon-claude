import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

theorem expDeriv : ArithmeticCondition_538 := by
  intro evalEqPow n s y v L hs hs0
  set χ : ℝ → ℝ := fun x => 3 - x - Real.exp x with hχ
  have hDifferentiableAtEqBy_2 : deriv χ = fun x => -1 - Real.exp x := by
    funext x
    have h : HasDerivAt χ (0 - 1 - Real.exp x) x :=
      (((hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x)).sub (Real.hasDerivAt_exp x))
    rw [h.deriv]; ring
  have hDerivEqExp : deriv (deriv χ) = fun x => -Real.exp x := by
    rw [hDifferentiableAtEqBy_2]
    funext x
    have h : HasDerivAt (fun x => -1 - Real.exp x) (0 - Real.exp x) x :=
      (hasDerivAt_const x (-1 : ℝ)).sub (Real.hasDerivAt_exp x)
    rw [h.deriv]; ring
  have hχs : ContDiff ℝ 2 χ := (contDiff_const.sub contDiff_id).sub Real.contDiff_exp
  have hsdImpl : DifferentiableAt ℝ s y := hs.differentiableAt (by norm_num)
  have hBallMembership_4 : Hyperbolic.fderivInProof (fun z => 3 - s z - Real.exp (s z)) y v =
      (-1 - Real.exp (s y)) * Hyperbolic.fderivInProof s y v + (-Real.exp (s y)) * ‖fderivInProof_3 s y v‖ ^ 2 := by
    have h := evalEqPow.fderivInProof.2.2.1 (Hyperbolic.Space n) χ s y v hs hχs.contDiffAt
    rw [hDerivEqExp, hDifferentiableAtEqBy_2] at h
    exact h
  have hFderivIdentity_21 : fderivInProof_3 (fun z => 3 - s z - Real.exp (s z)) y v =
      ((-1 - Real.exp (s y) : ℝ) : ℂ) * fderivInProof_3 s y v := by
    have h := evalEqPow.first.real n χ s y v hsdImpl (hχs.differentiable (by norm_num) _)
    rw [hDifferentiableAtEqBy_2] at h
    exact h
  set σ := s y with hσ
  set E := Real.exp σ with hE
  have hE0 : 0 < E := Real.exp_pos σ
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr hs0
  have hinv : Real.exp (-σ) = E⁻¹ := Real.exp_neg σ
  have hmul : E * Real.exp (-σ) = 1 := by rw [hinv]; exact mul_inv_cancel₀ hE0.ne'
  have insertInProof_7 : -σ * E ≤ 1 - E := by
    have h1 := Real.add_one_le_exp (-σ)
    have h2 := mul_le_mul_of_nonneg_left h1 hE0.le
    nlinarith [hmul]
  refine ⟨?_, ?_⟩
  · have : E * (3 - σ - E + 4 * Real.exp (-σ)) = 3 * E + (-σ * E) - E ^ 2 + 4 := by
      have := hmul; ring_nf; ring_nf at this; linarith
    rw [this]; nlinarith
  · intro hL hBaseChangeIdentity_2
    rw [hBallMembership_4, hFderivIdentity_21, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hinv]
    set t := ‖fderivInProof_3 s y v‖ ^ 2 with ht
    have ht0Impl : 0 ≤ t := sq_nonneg _
    have hdivImpl : (-1 - E) ^ 2 * t / (4 * E⁻¹) = (1 + E) ^ 2 * t * E / 4 := by
      field_simp; ring
    rw [hdivImpl]
    have hq : 0 ≤ E * t * (1 - (1 + E) ^ 2 / 4) := by
      apply mul_nonneg (mul_nonneg hE0.le ht0Impl); nlinarith
    have algebraMapInProof_146 : 0 ≤ -σ := by linarith
    nlinarith [mul_nonneg (show 0 ≤ 2 - σ - 2 * E by linarith) hL, mul_nonneg hE0.le hBaseChangeIdentity_2]

end Arithmetic.MilnorWood.L2Extension
