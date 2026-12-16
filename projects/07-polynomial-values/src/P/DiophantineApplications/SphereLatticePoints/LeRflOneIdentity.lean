module
public import P.DiophantineApplications.SphereLatticePoints.ExpConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.IsAlgClosedValuationPrimesCondition
open Arithmetic.IntegerPointCounting Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

namespace ArithmeticConditionCondition_56

private def mvPolynomialCoeff_2 : Fin 4 → ℤ := Pi.single 0 1

private def sumEqSingleOfMem : (Fin 4 → ℤ) → ℂ := fun x => if x = mvPolynomialCoeff_2 then 1 else 0

private lemma dotProductSumUnivFourMem : mvPolynomialCoeff_2 ∈ piFinsetIcc_2 4 1 := by
  simp [piFinsetIcc_2, arithmeticInProof_14, mvPolynomialCoeff_2, dotProduct, Fin.sum_univ_four, Fintype.mem_piFinset, Fin.forall_fin_succ,
    Pi.single_apply]

private lemma oneIdentity_380 : arithmeticInProof_42 4 1 sumEqSingleOfMem = 1 := by
  unfold arithmeticInProof_42
  rw [Finset.sum_eq_single_of_mem mvPolynomialCoeff_2 dotProductSumUnivFourMem]
  · simp [sumEqSingleOfMem]
  · intro x _ hx
    simp [sumEqSingleOfMem, hx]

private lemma oneIdentity_475 : ballDetIdentity 4 1 sumEqSingleOfMem = 1 := by
  unfold ballDetIdentity arithmeticInProof_49
  have h0 : ∀ x, x ≠ mvPolynomialCoeff_2 → ‖sumEqSingleOfMem x‖ = 0 := fun x hx => by simp [sumEqSingleOfMem, hx]
  rw [Finset.sum_eq_single_of_mem mvPolynomialCoeff_2 dotProductSumUnivFourMem (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem mvPolynomialCoeff_2 dotProductSumUnivFourMem (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem mvPolynomialCoeff_2 dotProductSumUnivFourMem (fun x _ hx => by simp [h0 x hx]),
    Finset.sum_eq_single_of_mem mvPolynomialCoeff_2 dotProductSumUnivFourMem (fun x _ hx => by simp [h0 x hx])]
  simp [sumEqSingleOfMem]

end ArithmeticConditionCondition_56

open ArithmeticConditionCondition_56 in
theorem leRflOneIdentity : ArithmeticConditionCondition_56 := by
  intro K hK ε hε
  have h := hK ε hε 1 sumEqSingleOfMem le_rfl
  rw [oneIdentity_475, oneIdentity_380] at h
  norm_num at h
  linarith

end Arithmetic.IntegerPointCounting.IsAlgClosedValuationPrimesCondition
