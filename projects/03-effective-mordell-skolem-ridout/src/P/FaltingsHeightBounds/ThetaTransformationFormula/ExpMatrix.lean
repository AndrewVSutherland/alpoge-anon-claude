module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition4

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma unfoldTsumCongrEq_2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CharZeroDerivationRankGermData g M) : expInProof M τ c = evalDual M 1 τ c := by
  unfold expInProof expInProof_2 evalDual
  refine tsum_congr fun n => ?_
  simp [evalDual_2]
  rfl

private lemma mulIdentity_1119 (M : ℕ) (a : ℂ) (Q : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M) :
    evalDual M (C a * Q) τ c = a * evalDual M Q τ c := by
  unfold evalDual
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [evalDual_2, eval_mul, eval_C, mul_assoc]

private lemma matrixEqMvPolynomial_3 (a b : Fin g) :
    ∑ i, ∑ j, C ((Matrix.single a b (1 : ℂ)) i j) * X i * X j =
      (X a * X b : MvPolynomial (Fin g) ℂ) := by
  simp only [Matrix.single_apply, ite_and, apply_ite C, map_one, map_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

private lemma mvPolynomialEqMul_24 (p : arithmeticAbelianHeights g) :
    mvPolynomialInProof_172 (matrixInProof_67 p) = C (2 * Real.pi * I) * (X p.1.1 * X p.1.2) := by
  simp only [mvPolynomialInProof_172, matrixInProof_67, Matrix.add_apply, map_add, add_mul,
    Finset.sum_add_distrib, matrixEqMvPolynomial_3, map_mul, map_ofNat]
  ring

theorem expMatrix : ArithmeticAbelianHeightsCondition_344 := by
  intro hreg g M τ c
  refine ⟨unfoldTsumCongrEq_2 M τ c, fun hτ p => ?_⟩
  have hfunImpl : (fun t : ℂ => expInProof M (τ + t • matrixInProof_67 p) c) =
      fun t : ℂ => evalDual M 1 (τ + t • matrixInProof_67 p) c :=
    funext fun t => unfoldTsumCongrEq_2 M _ c
  have hd := (hreg g M 1 c).2.2.2 τ hτ (matrixInProof_67 p)
  have hNeInProof : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  unfold derivExp
  rw [hfunImpl, hd.deriv, one_mul, mvPolynomialEqMul_24, mulIdentity_1119,
    mul_div_cancel_left₀ _ hNeInProof]

end Arithmetic.AbelianHeights
