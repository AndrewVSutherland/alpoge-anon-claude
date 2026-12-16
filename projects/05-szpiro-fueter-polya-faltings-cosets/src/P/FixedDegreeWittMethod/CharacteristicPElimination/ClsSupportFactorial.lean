import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharP5
import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrix7
import P.AbcPolynomialMethod.AbcNullCertificates.SubmoduleDistinctSupportNonempty

namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3
open Arithmetic.E.MonicCondition

theorem inlBound_10 {S N S' N' : ℕ} (hS : S ≤ S') (hN : N ≤ N') : inlInProof_14 S N ≤ inlInProof_14 S' N' :=
  (Function.monotone_iterate_of_id_le nBound_21 hS N).trans
    (Monotone.iterate (f := inlInProof_2) (fun _ _ h => Nat.mul_le_mul (Nat.succ_le_succ h) h) S' hN)

theorem inlInProof_46 (S N S' N' : ℕ) (hS : S ≤ S') (hN : N ≤ N') : CharPElimination.PrimeCharPCondition_46 S N (inlInProof_14 S' N') := by
  intro p _ hp K _ _ _ ι _ _ dep Q γ h1 h2 h3 h4 h5
  obtain ⟨h, δ, a, b, c, d⟩ := Arithmetic.E.MonicCondition.filterInProof.algebraicClosureCharP S N p ((inlBound_10 hS hN).trans_lt hp) K ι dep Q γ h1 h2 h3 h4 h5
  exact ⟨h, δ, a, b, c.trans (inlBound_10 hS hN), d⟩

theorem numBoundBound : EffectiveFormLiftCondition_3 (vIdentity_12 inlInProof_14) (factorialVIdentityVIdentity inlInProof_14) :=
  vIdentity_40 CharPElimination.elimMapSum CharPElimination.arithmeticSubmoduleMatrix_38 CharPElimination.denNum_10 CharPElimination.denNum_11 CharPElimination.arithmeticSubmoduleMatrix_40
    IntegerPointTransfer.equivEqZero hGGIndepHspanHsize (ModelSubmoduleCondition.ltOfLeOfLtMulNonneg coreInProof_67) IntegerPointTransfer.hkCastNonneg IntegerPointTransfer.addSubCancel
    IntegerPointTransfer.arithmeticSubmoduleMatrix_36 IntegerPointTransfer.factorialInProof_13 inlInProof_46

theorem clsSupportFactorial : FinrankBoundSizeCondition arithmeticSubmoduleMatrix_25 :=
  finrankBoundValuationSubring hGGIndepHspanHsize IntegerPointTransfer.clsAddBound IntegerPointTransfer.supportIdentityLeTotalDegree IntegerPointTransfer.unfoldHa IntegerPointTransfer.mvPolynomialNumUniv IntegerPointTransfer.evalEqUniv_2 IntegerPointTransfer.clsSupport
    IntegerPointTransfer.factorialInProof_13

end Arithmetic.WittVectorMethod.ArithmeticCondition_3
