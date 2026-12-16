import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace liftCondition_182

open scoped ComplexConjugate
open Hyperbolic (Space detIdentity fderivInProof)

theorem cardBound_9 (X U V t : ℝ) (ht : 0 < t) (hXNeZero : 0 ≤ X) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : X ^ 2 ≤ U * V) : 2 * X ≤ t * U + t⁻¹ * V := by
  have key : 2 * t * X ≤ t ^ 2 * U + V := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ t ^ 2 * U + V := by positivity
    have h1 : (t ^ 2 * U + V) ^ 2 < (2 * t * X) ^ 2 := by
      exact pow_lt_pow_left₀ hc h0 (by norm_num)
    nlinarith [sq_nonneg (t ^ 2 * U - V), mul_pos ht ht]
  have e : t * U + t⁻¹ * V = (t ^ 2 * U + V) / t := by
    field_simp
  rw [e, le_div_iff₀ ht]
  linarith

theorem conjIdentity_15 {n : ℕ} (v a : Space n) (r : ℝ) :
    evalEqZero v (r • a) = (r : ℂ) * evalEqZero v a := by
  unfold evalEqZero
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem valueNonneg_9 {n : ℕ} (v : Space n) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem normLeDetIdentity_17 {n : ℕ} (v a : Space n) : ‖evalEqZero v a‖ ^ 2 ≤ detIdentity v * detIdentity a := by
  have h1 : ‖evalEqZero v a‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ := by
    unfold evalEqZero
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, Complex.norm_conj]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) (fun j => ‖a j‖)
  calc ‖evalEqZero v a‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ detIdentity v * detIdentity a := h2

theorem conjLeNorm (b r : ℂ) : (b * conj r).re ≤ ‖b‖ * ‖r‖ :=
  (Complex.re_le_norm _).trans (le_of_eq (by rw [norm_mul, Complex.norm_conj]))

end liftCondition_182

theorem liftCondition_182 : LiftCondition_11 := by
  intro normConj n τ ψ y v a b F A L f t ε ht hε hF hτ hL hf
  open liftCondition_182 in
  have hE : 0 < Real.exp (-ψ y) := Real.exp_pos _
  have algebraMapInProof_166 : Real.exp (-ψ y) ≤ Real.exp (-f) := Real.exp_le_exp.2 (by linarith)
  have hexpImpl : Real.exp (ψ y) = (Real.exp (-ψ y))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have pairInProof_27 : ‖evalEqZero v (Real.exp (-ψ y) • a)‖ = Real.exp (-ψ y) * ‖evalEqZero v a‖ := by
    rw [Arithmetic.MilnorWood.L2Extension.liftCondition_182.conjIdentity_15, norm_mul, Complex.norm_of_nonneg hE.le]
  have hΛ : τ y * L ≤ τ y * Hyperbolic.fderivInProof ψ y a := mul_le_mul_of_nonneg_left hL hτ
  set E := Real.exp (-ψ y) with hBallIdentity_2
  set Λ := Hyperbolic.fderivInProof ψ y a
  set lt := Hyperbolic.fderivInProof τ y a
  set r := fderivInProof_3 τ y a
  set P := evalEqZero v a
  refine ⟨fun hA hQ hP => ?_, fun hlt hAddLeMul => ?_⟩
  · set Q := τ y * L - lt - ‖r‖ ^ 2 / A with hQEqAdd
    have hreImpl := Arithmetic.MilnorWood.L2Extension.liftCondition_182.conjLeNorm b r
    have hPowIdentity_9 : 2 * (‖b‖ * ‖r‖) ≤ A * ‖b‖ ^ 2 * E⁻¹ + ‖r‖ ^ 2 * E / A := by
      rw [← div_eq_mul_inv, div_add_div _ _ hE.ne' hA.ne', le_div_iff₀ (mul_pos hE hA)]
      nlinarith [sq_nonneg (A * ‖b‖ - E * ‖r‖)]
    have hsum : polynomialMvPolynomial_2 τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) =
        (τ y * Λ - lt) * E + A * ‖b‖ ^ 2 * E⁻¹ - 2 * (b * (starRingEnd ℂ) r).re := by
      unfold polynomialMvPolynomial_2
      rw [hexpImpl]
      ring
    have hD : Q * E ≤ polynomialMvPolynomial_2 τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y)) := by
      rw [hsum]
      have e1 : Q * E = (τ y * L - lt) * E - ‖r‖ ^ 2 * E / A := by
        rw [hQEqAdd]; ring
      rw [e1]
      nlinarith
    have hAevalEqDerivation : 0 ≤ F * Q := mul_nonneg hF hQ
    have hX : (E * ‖P‖) ^ 2 ≤ (F * Real.exp (-f)) * (Q * E) := by
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (F * Q) := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = (F * Q * E) * E := by ring
        _ ≤ (F * Q * E) * Real.exp (-f) :=
          mul_le_mul_of_nonneg_left algebraMapInProof_166 (mul_nonneg hAevalEqDerivation hE.le)
        _ = (F * Real.exp (-f)) * (Q * E) := by ring
    have h2 := Arithmetic.MilnorWood.L2Extension.liftCondition_182.cardBound_9
      (E * ‖P‖) (F * Real.exp (-f)) (Q * E) t ht
      (by positivity) (by positivity) (mul_nonneg hQ hE.le) hX
    rw [pairInProof_27]
    have h3 : t⁻¹ * (Q * E) ≤
        t⁻¹ * (polynomialMvPolynomial_2 τ ψ y a b + ‖b‖ ^ 2 * ((τ y + A) * Real.exp (ψ y))) :=
      mul_le_mul_of_nonneg_left hD (inv_nonneg.2 ht.le)
    linarith
  · have hd : polynomialMvPolynomial_2 τ ψ y a 0 = (τ y * Λ - lt) * E := by
      unfold polynomialMvPolynomial_2
      simp
      rfl
    have ha := Arithmetic.MilnorWood.L2Extension.liftCondition_182.valueNonneg_9 a
    have hvImpl := Arithmetic.MilnorWood.L2Extension.liftCondition_182.valueNonneg_9 v
    have hpos : 0 ≤ (τ y * Λ - lt) * E + ε ^ 2 * Hyperbolic.detIdentity a * E := by
      have : 0 ≤ τ y * Λ - lt + ε ^ 2 * Hyperbolic.detIdentity a := by linarith
      nlinarith
    have hX : (E * ‖P‖) ^ 2 ≤
        (ε * Hyperbolic.detIdentity a * E) * (ε * Hyperbolic.detIdentity v * Real.exp (-f)) := by
      have hcs := Arithmetic.MilnorWood.L2Extension.liftCondition_182.normLeDetIdentity_17 v a
      calc (E * ‖P‖) ^ 2 = E ^ 2 * ‖P‖ ^ 2 := by ring
        _ ≤ E ^ 2 * (Hyperbolic.detIdentity v * Hyperbolic.detIdentity a) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (Hyperbolic.detIdentity a * Hyperbolic.detIdentity v * E) * E := by ring
        _ ≤ (Hyperbolic.detIdentity a * Hyperbolic.detIdentity v * E) * (ε ^ 2 * Real.exp (-f)) :=
          mul_le_mul_of_nonneg_left hAddLeMul (by positivity)
        _ = (ε * Hyperbolic.detIdentity a * E) * (ε * Hyperbolic.detIdentity v * Real.exp (-f)) := by ring
    have h2 := Arithmetic.MilnorWood.L2Extension.liftCondition_182.cardBound_9
      (E * ‖P‖) (ε * Hyperbolic.detIdentity a * E) (ε * Hyperbolic.detIdentity v * Real.exp (-f)) 1 one_pos
      (by positivity) (by positivity) (by positivity) hX
    rw [pairInProof_27, hd]
    have h3 : 0 ≤ t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * Hyperbolic.detIdentity a * E) :=
      mul_nonneg (inv_nonneg.2 ht.le) hpos
    have e : t⁻¹ * ((τ y * Λ - lt) * E) + (t⁻¹ * ε ^ 2 + ε) * (Hyperbolic.detIdentity a * E) +
        ε * (Hyperbolic.detIdentity v * Real.exp (-f)) =
        t⁻¹ * ((τ y * Λ - lt) * E + ε ^ 2 * Hyperbolic.detIdentity a * E) +
        ε * Hyperbolic.detIdentity a * E + ε * Hyperbolic.detIdentity v * Real.exp (-f) := by ring
    rw [e]
    simp only [one_mul, inv_one] at h2
    linarith

end Arithmetic.MilnorWood.L2Extension
