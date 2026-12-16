module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open MvPolynomial Arithmetic.V.DegreeOneTransfer
open Arithmetic.V (derivationInProof_2)

theorem mvPolynomialInductionOn : MvPolynomialEvalCondition_22 := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, derivationInProof_2]
  | add p q hp hq => simp only [specialize, derivationInProof_2, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, derivationInProof_2, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
