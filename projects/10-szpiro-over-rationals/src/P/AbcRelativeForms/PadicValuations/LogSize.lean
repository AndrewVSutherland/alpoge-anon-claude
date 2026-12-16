import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsSupportFactorial
import P.FixedDegreeWittMethod.BlowupSubstitution.LogFactorial
import P.AbcRelativeForms.PadicValuations.FinrankBoundTower
import P.EffectiveVojtaInequality.RestrictionOfScalars.AbcStatementComputableRelativeAbc

namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3
open Arithmetic.E.MonicCondition

def vIdentityInl (logInProof : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ := ((vIdentity_12 inlInProof_14 ∘ arithmeticSubmoduleMatrix_25) ∘ size) ∘ logFactorial_4 logInProof

def logFactorialLog (B : ℕ → ℕ) (logInProof : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  finrankBoundSize (logFactorial_4 logInProof) (finrankBoundSize size (finrankBoundSize arithmeticSubmoduleMatrix_25
    fun g m => (B (factorialVIdentityVIdentity inlInProof_14 g m) + 1) * factorialVIdentityVIdentity inlInProof_14 g m))

def logSize_3 (B : ℕ → ℕ) (logInProof : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  finrankBoundTower (vIdentityInl logInProof size) (logFactorialLog B logInProof size)

variable {B : ℕ → ℕ} {logInProof : ℕ → ℕ → ℕ} {size : ℕ → ℕ}

theorem logSize_5 (hB : CardCondition_5 B) (hA : FinrankBoundLogCondition logInProof size) :
    ModelCardCondition (vIdentityInl logInProof size) (logFactorialLog B logInProof size) :=
  sizeGtAdd hB numBoundBound clsSupportFactorial hA (logLogFactorial Arithmetic.WittVectorMethod.primeCharP_3 logInProof)

theorem abcStatementSharpInequalityAt_6 (hB : CardCondition_5 B) (hA : FinrankBoundLogCondition logInProof size) (d n : ℕ) :
    AbcStatement.SharpInequalityAt d (1 / (n + 1)) (logSize_3 B logInProof size d n) :=
  abcStatementSharpInequalityAt_3 (logSize_5 hB hA) d n

theorem abcStatementSharpInequalityAt_4 (hA : FinrankBoundLogCondition logInProof size) (d n : ℕ) :
    AbcStatement.SharpInequalityAt d (1 / (n + 1)) (logSize_3 Arithmetic.E.constantZero logInProof size d n) :=
  abcStatementSharpInequalityAt_6 Arithmetic.constantZeroInProof hA d n

end Arithmetic.WittVectorMethod.ArithmeticCondition_3
