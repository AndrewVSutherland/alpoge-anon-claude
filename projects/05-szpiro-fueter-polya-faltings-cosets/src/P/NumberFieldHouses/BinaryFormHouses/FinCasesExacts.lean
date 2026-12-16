import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition2

open scoped BigOperators
noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

namespace NumberFieldMvPolynomialCondition_46

theorem evalEqRangeCoeff_2 {S : Type} [CommRing S] {r : ℕ} (z : IhCases r → S) (G : MvPolynomial (Fin 2) S) :
    eval z (mvPolynomialIteratedPreimage S r G) = rangeCoeff G (z IhCases.polynomialMvPolynomial_4) (z IhCases.valuationEqSubring) := by
  have h : mvPolynomialIteratedPreimage S r G = rename ![IhCases.polynomialMvPolynomial_4, IhCases.valuationEqSubring] G := by
    rw [mvPolynomialIteratedPreimage, rename_eq_aeval]
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [h, eval_rename, rangeCoeff]
  congr 2
  funext i
  fin_cases i <;> rfl

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem evalEqPart (R : NumberFieldNumDenBetaData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.encodeBound G K') (mvPolynomialInProof_227 (𝓞 F) r) = ∏ j, R.part j ^ ex r j := by
  simp [mvPolynomialInProof_227, map_prod, NumberFieldNumDenBetaData.encodeBound]

theorem evalEqMvPolynomial_12 (R : NumberFieldNumDenBetaData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.encodeBound G K') (mvPolynomialInProof_93 (𝓞 F) r) = R.mvPolynomialInProof_4 := by
  simp [mvPolynomialInProof_93, map_prod, NumberFieldNumDenBetaData.encodeBound, NumberFieldNumDenBetaData.mvPolynomialInProof_4]

theorem evalEqValue_2 (R : NumberFieldNumDenBetaData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.encodeBound G K') (mvPolynomialIteratedPreimage (𝓞 F) r (R.natDegreeIdentity G)) = R.valueImpl G := by
  rw [evalEqRangeCoeff_2]
  rfl

end NumberFieldMvPolynomialCondition_46

open NumberFieldMvPolynomialCondition_46 in
theorem finCasesExacts_3 : NumberFieldMvPolynomialCondition_46 := by
  intro F _ _ q r K' G B a b R hR i
  have hvImpl := evalEqValue_2 R G K'
  have hp := evalEqPart R G K'
  have hg := evalEqMvPolynomial_12 R G K'
  match i with
  | 0 =>
    simp only [hNeBoundedDegree, Matrix.cons_val_zero, map_sub, map_mul, map_pow, eval_C, eval_X, hvImpl]
    simp only [NumberFieldNumDenBetaData.encodeBound, Sum.elim_inl, Matrix.cons_val]
    rw [← hR.isOpenMemTarget]
    ring
  | 1 =>
    simp only [hNeBoundedDegree, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul, eval_C, eval_X, hvImpl, hp]
    simp only [NumberFieldNumDenBetaData.encodeBound, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.split
  | 2 =>
    simp only [hNeBoundedDegree, Matrix.cons_val, map_sub, map_mul, eval_C, eval_X]
    simp only [NumberFieldNumDenBetaData.encodeBound, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.isOpenMemTarget
  | 3 =>
    simp only [hNeBoundedDegree, Matrix.cons_val, map_sub, map_mul, map_pow, eval_X, hg]
    simp only [NumberFieldNumDenBetaData.encodeBound, Sum.elim_inl, Matrix.cons_val, sub_self]
  | 4 =>
    simp only [hNeBoundedDegree, Matrix.cons_val, map_sub, map_add, map_mul, eval_C, eval_X]
    simp only [NumberFieldNumDenBetaData.encodeBound, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.normIdentity_2

end Arithmetic.BinaryForms
