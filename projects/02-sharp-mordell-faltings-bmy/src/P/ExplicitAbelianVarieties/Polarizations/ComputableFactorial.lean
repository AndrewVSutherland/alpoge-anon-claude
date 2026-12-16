import P.ExplicitAbelianVarieties.ThetaHeightBounds.ValuationIdentityLogHeight
import P.ExplicitAbelianVarieties.ThetaConstants.FactorialComputable
import P.ExplicitAbelianVarieties.ThetaConstants.RootInfinitePlace
import P.ExplicitAbelianVarieties.ThetaHeightBounds.MvPolynomialIsHomogeneousCondition

open ExplicitBounds.NatRecIntEquivNatTheory
namespace ExplicitAbelianVarieties

open IsWeightedHomogeneousLogHeightTheory QExpansionSystems

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

private theorem factorialNeZero_3 (g : ℕ) : factorialInProof g ≠ 0 := by
  unfold factorialInProof
  positivity

theorem factorialDivisibility_5 (g : ℕ) : 8 ∣ factorialInProof g :=
  Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _

theorem factorialNeZero (e : ℕ → ℕ) (g : ℕ) : factorialInProof_47 e g ≠ 0 :=
  mul_ne_zero (factorialNeZero_3 g) (Nat.factorial_ne_zero _)

theorem evenIffTwoDvdFactorialMatrix (h : MvPolynomialCardCondition_3 e C) {g M : ℕ} (hM : M ≠ 0) (hd : factorialInProof_47 e g ∣ M) :
    NumberFieldLogHeightCondition_4 g M (boundSizeFactorial e C g M) :=
  boundGt h leftNeZeroOfMulRightNeZeroOfMul rootInfinitePlace keyEval
    (leAddLeftFree leftNeZeroOfMulRightNeZeroOfMul rootInfinitePlace keyEval)
    (even_iff_two_dvd.2 ((show 2 ∣ 8 by norm_num).trans (factorialDivisibility_5 g)))
    ((factorialMatrix g).mulNeZeroProdNeZeroIff addCommInProof reflTail (factorialNeZero_3 g)) hM hd
    ((factorialMatrix g).factorialInProof_78 addCommInProof reflTail neIffEvenTwo matrixCondition_15 keyElim (by
      positivity) hM
      ((show 4 ∣ 8 by norm_num).trans (factorialDivisibility_5 g)) ((dvd_mul_right _ _).trans hd))

theorem factorialInProof_96 (h : MvPolynomialCardCondition_3 e C) : ComputableCondition_2 (factorialInProof_47 e) (factorialInProof_62 e C) :=
  fun g =>
  ⟨factorialNeZero e g, (factorialDivisibility_5 g).mul_right _,
    evenIffTwoDvdFactorialMatrix h (factorialNeZero e g) dvd_rfl⟩

private theorem computableGtFactorial_11 :
    Computable factorialInProof ∧ Computable fun g => denseInProof_4 g (factorialInProof g) :=
  have h : Computable factorialInProof := by
    unfold factorialInProof
    fun_prop
  ⟨h, computableInProof_3.comp .id h⟩

theorem computableBoundSize (he : Computable e) : Computable (boundSize e) := by
  have h := (IsLeftHeightTheory.computableGtBound he).comp
    ((computableGtSize computableInProof_3).2.comp
      (Computable.id.pair computableGtFactorial_11.1))
  unfold boundSize
  simpa only [id] using h

theorem computableFactorial_2 (he : Computable e) : Computable (factorialInProof_47 e) := by
  have ⟨h₁, h₂⟩ := computableGtFactorial_11
  have h₃ := (computableGtSize computableInProof_3).1.comp (Computable.id.pair h₁)
  have h := IntEquivNatListReverseTheory.computableGtMul h₁ (IntEquivNatListReverseTheory.computableGtFactorial_3
    (IntEquivNatListReverseTheory.computableGtAdd (IntEquivNatListReverseTheory.computableGtAdd (computableBoundSize he)
    (IntEquivNatListReverseTheory.computableGtMul (IntEquivNatListReverseTheory.computableGtMul h₃
      (IntEquivNatListReverseTheory.computableGtPow_4 h₁ (IntEquivNatListReverseTheory.computableGtMul (.const 2) .id))) h₂))
      h₂))
  unfold factorialInProof_47 transcendentalEqFinrank
  simpa only [id, boundSize] using h

theorem computableFactorial_8 (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (factorialInProof_62 e C) := by
  have h₁ : Computable fun x : ℕ × ℕ => boundSize e x.1 := (computableBoundSize he).comp .fst
  have h₂ : Computable fun g =>
    systemInProof_2 (factorialInProof_20 g (factorialInProof_47 e g) (4 * (g + 1).factorial)) :=
    computableInProof.comp (computableGtFactorial_5 .id (computableFactorial_2 he) (by fun_prop))
  exact IntEquivNatListReverseTheory.computableGtAdd (IntEquivNatListReverseTheory.computableGtMul
    (IntEquivNatListReverseTheory.computableGtMul h₁ (IntEquivNatListReverseTheory.computableGtAdd (h₂.comp .fst)
    (.const 1))) .snd)
    (IntEquivNatListReverseTheory.computableGtSum_2 (IntEquivNatListReverseTheory.computableGt_14
      (IntEquivNatListReverseTheory.computableGtRange_4 h₁) (h := fun x n =>
      C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end ExplicitAbelianVarieties
