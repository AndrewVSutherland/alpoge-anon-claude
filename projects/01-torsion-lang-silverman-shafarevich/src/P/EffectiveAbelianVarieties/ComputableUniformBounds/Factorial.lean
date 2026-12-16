import P.EffectiveAbelianVarieties.ComputableUniformBounds.SizeInrMemDisjSum
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Dense
import P.EffectiveAbelianVarieties.QExpansionSystems.FactorialComputable
import P.EffectiveAbelianVarieties.ComputableUniformBounds.KeyEval
import P.EffectiveAbelianVarieties.ComputableUniformBounds.LeftNeZeroOfMulRightNeZeroOfMul
import P.EffectiveAbelianVarieties.ComputableUniformBounds.RootInfinitePlace

namespace ExplicitAbelianVarieties

open IsWeightedHomogeneousLogHeightTheory QExpansionSystems

def factorialInProof_47 (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  factorialInProof g * (transcendentalEqFinrank e (denseInProof_4 g (factorialInProof g)) g (factorialInProof g)).factorial

def boundSize (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  IsLeftHeightTheory.bound e (size (denseInProof_4 g (factorialInProof g)) g (factorialInProof g))

def boundSizeFactorial (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g M d : ℕ) : ℕ :=
  boundSize e g * (systemInProof_2 (factorialInProof_20 g M (4 * (g + 1).factorial)) + 1) * d +
    ∑ n ∈ Finset.range (boundSize e g), C n d

def factorialInProof_62 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := boundSizeFactorial e C g (factorialInProof_47 e g) d

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem factorialNeZero_3 (g : ℕ) : factorialInProof g ≠ 0 := by
  unfold factorialInProof
  positivity

theorem factorialDivisibility_5 (g : ℕ) : 8 ∣ factorialInProof g :=
  Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _

theorem factorialNeZero (e : ℕ → ℕ) (g : ℕ) : factorialInProof_47 e g ≠ 0 :=
  mul_ne_zero (factorialNeZero_3 g) (Nat.factorial_ne_zero _)

theorem evenIffTwoDvdFactorialMatrix (h : MvPolynomialCardCondition_3 e C) {g M : ℕ} (hM : M ≠ 0) (hd : factorialInProof_47 e g ∣ M) :
    NumberFieldLogHeightCondition_4 g M (boundSizeFactorial e C g M) :=
  boundGt h leftNeZeroOfMulRightNeZeroOfMul rootInfinitePlace keyEval (leAddLeftFree leftNeZeroOfMulRightNeZeroOfMul rootInfinitePlace keyEval)
    (even_iff_two_dvd.2 ((show 2 ∣ 8 by norm_num).trans (factorialDivisibility_5 g)))
    ((factorialMatrix g).mulNeZeroProdNeZeroIff addCommInProof reflTail (factorialNeZero_3 g)) hM hd
    ((factorialMatrix g).factorialInProof_78 addCommInProof reflTail neIffEvenTwo matrixCondition_15 keyElim (by positivity) hM
      ((show 4 ∣ 8 by norm_num).trans (factorialDivisibility_5 g)) ((dvd_mul_right _ _).trans hd))

theorem factorialInProof_96 (h : MvPolynomialCardCondition_3 e C) : ComputableCondition_2 (factorialInProof_47 e) (factorialInProof_62 e C) := fun g =>
  ⟨factorialNeZero e g, (factorialDivisibility_5 g).mul_right _, evenIffTwoDvdFactorialMatrix h (factorialNeZero e g) dvd_rfl⟩

theorem computableGtFactorial_11 :
    Computable factorialInProof ∧ Computable fun g => denseInProof_4 g (factorialInProof g) :=
  have h : Computable factorialInProof := by
    unfold factorialInProof
    fun_prop
  ⟨h, computableInProof_3.comp .id h⟩

theorem computableBoundSize (he : Computable e) : Computable (boundSize e) := by
  have h := (IsLeftHeightTheory.computableGtBound he).comp
    ((computableGtSize computableInProof_3).2.comp (Computable.id.pair computableGtFactorial_11.1))
  unfold boundSize
  simpa only [id] using h

theorem computableFactorial_2 (he : Computable e) : Computable (factorialInProof_47 e) := by
  have ⟨h₁, h₂⟩ := computableGtFactorial_11
  have h₃ := (computableGtSize computableInProof_3).1.comp (Computable.id.pair h₁)
  have h := ComputableAlgebraicNumbers.affineHeightIdeal.mul h₁ (ComputableAlgebraicNumbers.affineHeightIdeal.instFactorialMax (ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.add (computableBoundSize he)
    (ComputableAlgebraicNumbers.affineHeightIdeal.mul (ComputableAlgebraicNumbers.affineHeightIdeal.mul h₃ (ComputableAlgebraicNumbers.affineHeightIdeal.pow h₁ (ComputableAlgebraicNumbers.affineHeightIdeal.mul (.const 2) .id))) h₂)) h₂))
  unfold factorialInProof_47 transcendentalEqFinrank
  simpa only [id, boundSize] using h

theorem computableFactorial_8 (he : Computable e) (hC : Computable₂ C) : Computable₂ (factorialInProof_62 e C) := by
  have h₁ : Computable fun x : ℕ × ℕ => boundSize e x.1 := (computableBoundSize he).comp .fst
  have h₂ : Computable fun g => systemInProof_2 (factorialInProof_20 g (factorialInProof_47 e g) (4 * (g + 1).factorial)) :=
    computableInProof.comp (computableGtFactorial_5 .id (computableFactorial_2 he) (by fun_prop))
  exact ComputableAlgebraicNumbers.affineHeightIdeal.add (ComputableAlgebraicNumbers.affineHeightIdeal.mul (ComputableAlgebraicNumbers.affineHeightIdeal.mul h₁ (ComputableAlgebraicNumbers.affineHeightIdeal.add (h₂.comp .fst) (.const 1))) .snd)
    (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtSum (ComputableAlgebraicNumbers.affineHeightIdeal.map (ComputableAlgebraicNumbers.affineHeightIdeal.computableGtRange h₁) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end ExplicitAbelianVarieties
