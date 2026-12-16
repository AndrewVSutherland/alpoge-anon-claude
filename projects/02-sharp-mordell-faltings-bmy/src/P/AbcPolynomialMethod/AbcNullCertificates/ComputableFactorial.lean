import P.AbcPolynomialMethod.AbcNullCertificates.ZeroLe
import P.AbcPolynomialMethod.AbcNullCertificates.FinCasesArithmeticAction
import P.AbcPolynomialMethod.AbcNullCertificates.InfiniteOfInjective
import P.AbcPolynomialMethod.AbcNullCertificates.CastNeZeroOut
import P.AbcPolynomialMethod.AbcNullCertificates.MulLeMulRightSupp
import P.AbcPolynomialMethod.AbcNullCertificates.DegreeNonnegZeroLeOne
import P.AbcPolynomialMethod.AbcNullCertificates.SupportNonemptyWeightedHomogeneous
import P.AbcPolynomialMethod.AbcNullCertificates.SupportNonemptySubmod
import P.AbcPolynomialMethod.AbcNullCertificates.UnfoldMulLeMulLeft
import P.AbcPolynomialMethod.AbcNullCertificates.PrimrecToComp
import P.AbcPolynomialMethod.AbcNullCertificates.ArithmeticBoundedDegree
import P.AbcPolynomialMethod.AbcNullCertificates.MulLeMulRightMatrix
import P.AbcPolynomialMethod.DerivativeIdealElimination.Elim

namespace Arithmetic.BinaryForms.MonicCondition

theorem factorialMulLeMulRight (m N : ℕ) (hN : 2 * m + 3 ≤ N) : PrimeCharPCondition_31 m N ((N + 1) ^ (4 * m + 2)) := by
  have le : WittCoordinateVanishing.factorialInProof_5 2 m N ≤ (N + 1) ^ (4 * m + 2) :=
    calc _ ≤ (N + 1) * (N + 1) * (N + 1) ^ (2 * m) * (N + 1) ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  intro p _ hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨h, δ, a, b, c, e⟩ := WittCoordinateVanishing.elim p K 2 m N Q γ (by omega) (le.trans_lt hp) h₀ h₁ h₂
  exact ⟨h, δ, a, b, c.trans le, e⟩

theorem factorialInProof_40 (q : ℕ) : IhCasesCondition q (arithmeticMonicCondition q) (sizeDepthFactorial q) (factorialInProof_7 q) :=
  zeroLe (mulLeMulRightSupp (infiniteOfInjective finCasesArithmeticAction) castNeZeroOut) (supportNonemptySubmod degreeNonnegZeroLeOne supportNonemptyWeightedHomogeneous)
    (fun q l => Arithmetic.E.MonicCondition.filterInProof.outPrime_3 2 q _ _ l
      (Arithmetic.E.MonicCondition.filterInProof.arithmeticBoundedDegree 2 (q + 1) (arithmeticMonicCondition_2 q) (arithmeticMonicCondition_4 q) (unfoldMulLeMulLeft q).1 (unfoldMulLeMulLeft q).2 l))
    factorialMulLeMulRight q

theorem computableInProof_13 (q : ℕ) : Computable (sizeDepthFactorial q) := (primrecToComp q).1

theorem computableFactorial_15 (q : ℕ) : Computable (factorialInProof_7 q) := (primrecToComp q).2

theorem computableFactorial_25 :
    Computable (sizeDepthFactorial 3) ∧ Computable (factorialInProof_7 3) ∧ IhCasesCondition 3 (arithmeticMonicCondition 3) (sizeDepthFactorial 3) (factorialInProof_7 3) :=
  ⟨computableInProof_13 3, computableFactorial_15 3, factorialInProof_40 3⟩

end Arithmetic.BinaryForms.MonicCondition
