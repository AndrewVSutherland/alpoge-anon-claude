import P.AbcPolynomialMethod.TowerConstants.SizeMvPolynomial
import P.NumberFieldHouses.EffectiveCurveHeights.AllDegreesFormRange

namespace Arithmetic.D.ExplicitConstantsFormImpl

def Poly (y e a : ℕ) : Prop := a ≤ (y + 2) ^ e
def ExpCondition_11 (y e a : ℕ) : Prop := a ≤ 2 ^ (y + 2) ^ e

variable {y e e' a b : ℕ}

theorem Poly.mono (h : Poly y e a) (he : e ≤ e') : Poly y e' a := h.trans (Nat.pow_le_pow_right (by omega) he)
theorem Poly.const (e : ℕ) (h : a ≤ 2 ^ e) : Poly y e a := h.trans (Nat.pow_le_pow_left (by omega) e)
theorem Poly.mul (h : Poly y e a) (h' : Poly y e' b) : Poly y (e + e') (a * b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm
theorem Poly.add (h : Poly y e a) (h' : Poly y e' b) : Poly y (max e e' + 1) (a + b) := by
  have h₁ : a ≤ _ := h.mono (le_max_left e e')
  have h₂ : b ≤ _ := h'.mono (le_max_right e e')
  rw [Poly, pow_succ, mul_add]
  omega
theorem Poly.intermediateFieldGt (h : Poly y e a) : Poly y e (a - b) := (Nat.sub_le _ _).trans h
theorem Poly.pow (h : Poly y e a) : Poly y (e * b) (a ^ b) := (Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm
theorem Poly.powLeExp_3 (h : Poly y e a) : ExpCondition_11 y e (2 ^ a) := Nat.pow_le_pow_right two_pos h
theorem Poly.eeInProof (h : Poly y e a) : ExpCondition_11 y e a := Nat.lt_two_pow_self.le.trans h.powLeExp_3
theorem ExpCondition_11.mono (h : ExpCondition_11 y e a) (he : e ≤ e') : ExpCondition_11 y e' a := h.trans (Poly.powLeExp_3 (Poly.mono le_rfl he))
theorem ExpCondition_11.mul (h : ExpCondition_11 y e a) (h' : ExpCondition_11 y e' b) : ExpCondition_11 y (max e e' + 1) (a * b) :=
  ((Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm).trans (Poly.add (y := y) le_rfl le_rfl).powLeExp_3
theorem ExpCondition_11.add (h : ExpCondition_11 y e a) (h' : ExpCondition_11 y e' b) : ExpCondition_11 y (max e e' + 1) (a + b) :=
  have two : ∀ e, 2 ≤ 2 ^ (y + 2) ^ e := fun e => Nat.le_self_pow (by positivity) 2
  ((Nat.add_le_add h h').trans (Nat.add_le_mul (two e) (two e'))).trans (ExpCondition_11.mul (y := y) le_rfl le_rfl)
theorem ExpCondition_11.intermediateFieldGt (h : ExpCondition_11 y e a) : ExpCondition_11 y e (a - b) := (Nat.sub_le _ _).trans h
theorem ExpCondition_11.pow (h : ExpCondition_11 y e a) (h' : Poly y e' b) : ExpCondition_11 y (e + e') (a ^ b) :=
  ((Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm).trans (Poly.mul (y := y) le_rfl h').powLeExp_3
theorem ExpCondition_11.instFactorialMax (h : Poly y e a) : ExpCondition_11 y (e + e) a.factorial := (Nat.factorial_le_pow a).trans (h.eeInProof.pow h)

theorem logLePow_2 (a N d : ℕ) :
    MvPolynomialTotalDegreeCondition_5 DepZMODTheory.sizeMvPolynomial blockSize (arithmeticFactorial arithmeticInProof_37) a N d ≤ 2 ^ (a + N + d + 2) ^ 16000 := by
  have var : ∀ {x}, x ≤ a + N + d → Poly (a + N + d) 1 x := fun h => by rw [Poly, pow_one]; omega
  have ha := var (x := a) (by omega)
  have hN := var (x := N) (by omega)
  have hd := var (x := d) (by omega)
  have singleIdentity := ha.eeInProof
  have matrixInProof_52 := hN.eeInProof
  have mvPolynomialInProof_20 := hd.eeInProof
  generalize a + N + d = y at ha hN hd singleIdentity matrixInProof_52 mvPolynomialInProof_20 ⊢
  have h : Poly y 190 (blockSize (primeWittVector a N d)) ∧ ExpCondition_11 y 100 (arithmeticFactorial arithmeticInProof_37 a N d) := by
    delta blockSize kappa1 normFormConstant primitiveElementConstant primeWittVector primeWittVector_2 arithmeticFactorial arithmeticInProof_8 arithmeticInProof_44 arithmeticInProof_33 arithmeticInProof_26 arithmeticInProof_38 arithmeticInProof_31 arithmeticAbelianHeights_9
      factorialInProof_14 arithmeticInProof_37 arithmeticInProof_73 arithmeticInProof_77 arithmeticInProof_74 arithmeticInProof_61 arithmeticInProof_36 arithmeticInProof_63
      algebraMapNeZero submoduleInProof_26
    refine ⟨?_, ?_⟩
    all_goals
      first | with_reducible apply Poly.mono | with_reducible apply ExpCondition_11.mono
      case h =>
        repeat' with_reducible first
          | assumption | apply Poly.add | apply Poly.mul | apply Poly.intermediateFieldGt | apply Poly.pow | apply ExpCondition_11.add
          | apply ExpCondition_11.mul | apply ExpCondition_11.intermediateFieldGt | apply ExpCondition_11.pow | apply ExpCondition_11.instFactorialMax | apply Poly.eeInProof
          | exact Poly.const 1 (by decide) | exact Poly.const 3 (by decide) | exact Poly.const 7 (by decide)
      decide
  have hB : ExpCondition_11 y _ (DepZMODTheory.sizeMvPolynomial (blockSize (primeWittVector a N d))) := (h.1.add (Poly.const 1 le_rfl)).pow.powLeExp_3
  have one : ExpCondition_11 y 1 1 := (Poly.const 1 one_le_two).eeInProof
  exact (h.2.mul ((hB.add ((hB.add one).mul h.1.eeInProof)).add one)).mono (by norm_num)

end Arithmetic.D.ExplicitConstantsFormImpl

namespace Arithmetic.D

theorem powGt_109 : ArithmeticCondition_5 fun a N d => 2 ^ (a + N + d + 2) ^ 16000 :=
  fun a N d F _ _ hF G α β lam hD s t hst =>
    (blockSizeInProof_2 DepZMODTheory.cardCondition_18 blockSizeInProof (hcoefExp_2 rangeConstFinrank) submoduleMono_2 hdimLeCore a N d F hF G α β lam hD s t
      hst).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ExplicitConstantsFormImpl.logLePow_2 a N d)) (by
        have h₀ : ∀ x : F, 0 ≤ AbcStatement.ht x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
        have h₁ : 0 ≤ supportCoeff_3 G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h₀ _
        have h₂ : 0 ≤ hP lam := Finset.sum_nonneg fun _ _ => h₀ _
        have h₃ : 1 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := modularFormCard.oneBound_5 F
        linarith [h₀ α, h₀ β]))

end Arithmetic.D
