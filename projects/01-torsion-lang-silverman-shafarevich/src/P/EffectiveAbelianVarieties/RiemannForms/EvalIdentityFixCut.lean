import P.EffectiveAbelianVarieties.ComputableUniformBounds.Factorial
import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableAddSubgroupCondition

namespace ExplicitAbelianVarieties

open IsWeightedHomogeneousLogHeightTheory QExpansionSystems

def evalIdentityFixCut (e : ℕ → ℕ) (g : ℕ) : ℕ := factorialInProof_47 e g * factorialInProof_6 g

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem factorialDivisibility_2 (e : ℕ → ℕ) (g : ℕ) : factorialInProof_6 g ∣ evalIdentityFixCut e g := dvd_mul_left _ _

theorem mulNeZeroTwoNeZeroGt (h : MvPolynomialCardCondition_3 e C) :
    ComputableCondition_2 (evalIdentityFixCut e) fun g => boundSizeFactorial e C g (evalIdentityFixCut e g) := fun g =>
  have z : evalIdentityFixCut e g ≠ 0 :=
    mul_ne_zero (factorialNeZero e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((factorialDivisibility_5 g).mul_right _).mul_right _, evenIffTwoDvdFactorialMatrix h z (dvd_mul_right _ _)⟩

theorem computableInProof_8 (he : Computable e) : Computable (evalIdentityFixCut e) := by
  have h : Computable fun g => denseInProof_4 g 2 := computableInProof_3.comp .id (.const 2)
  have h' : Computable factorialInProof_6 := by
    unfold factorialInProof_6
    exact ComputableAlgebraicNumbers.affineHeightIdeal.mul (.const 2) (ComputableAlgebraicNumbers.affineHeightIdeal.instFactorialMax (ComputableAlgebraicNumbers.affineHeightIdeal.mul (by fun_prop) h))
  unfold evalIdentityFixCut
  exact ComputableAlgebraicNumbers.affineHeightIdeal.mul (computableFactorial_2 he) h'

theorem computableGt_27 (he : Computable e) (hC : Computable₂ C) {M : ℕ → ℕ} (hM : Computable M) :
    Computable₂ fun g => boundSizeFactorial e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => boundSize e x.1 := (computableBoundSize he).comp .fst
  have h₂ : Computable fun g => systemInProof_2 (factorialInProof_20 g (M g) (4 * (g + 1).factorial)) :=
    computableInProof.comp (computableGtFactorial_5 .id hM (by fun_prop))
  exact ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.mul (ComputableAlgebraicNumbers.affineHeightIdeal.mul h₁ (ComputableAlgebraicNumbers.affineHeightIdeal.add (h₂.comp .fst) (.const 1))) .snd)
    (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtSum (ComputableAlgebraicNumbers.affineHeightIdeal.map (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtRange h₁) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

theorem computableDivisibility (h : ComputableCondition) :
    ∃ M C', Computable M ∧ Computable₂ C' ∧ ComputableCondition_2 M C' ∧ ∀ g, factorialInProof_6 g ∣ M g :=
  have ⟨e, _, he, hC, h⟩ := h
  ⟨_, _, computableInProof_8 he, computableGt_27 he hC (computableInProof_8 he), mulNeZeroTwoNeZeroGt h,
    factorialDivisibility_2 e⟩

end ExplicitAbelianVarieties
