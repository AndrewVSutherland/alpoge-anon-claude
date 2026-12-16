import P.FixedDegreeWittMethod.CharacteristicPElimination.DenNum
import P.FixedDegreeWittMethod.CharacteristicPElimination.CardCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialElimInr
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MulMemSpanSingletonMul
import P.FixedDegreeWittMethod.CharacteristicPElimination.RenameElimInr
import P.FixedDegreeWittMethod.CharacteristicPElimination.Clear
import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrix4
import P.FixedDegreeWittMethod.CharacteristicPElimination.CardKey
import P.FixedDegreeWittMethod.CharacteristicPElimination.ToAddSubgroupCastZero
import P.FixedDegreeWittMethod.CharacteristicPElimination.SelectSelectAddSelectNot
import P.FixedDegreeWittMethod.CharacteristicPElimination.HderivPderiv
import P.FixedDegreeWittMethod.CharacteristicPElimination.WittVector
import P.FixedDegreeWittMethod.CharacteristicPElimination.AddSubgroup
import P.FixedDegreeWittMethod.CharacteristicPElimination.WittVector2
import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharP4
import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharP3
import P.FixedDegreeWittMethod.BlowupSubstitution.CoordBlowupSubst
import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrix3
import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeArithmetic
import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeArithmetic2
import P.FixedDegreeWittMethod.CharacteristicPElimination.FinsuppWeight
import P.FixedDegreeWittMethod.CharacteristicPElimination.FinrankBoundUniv
import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharP2
import P.FixedDegreeWittMethod.CharacteristicPElimination.Box
import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrix
import P.FixedDegreeWittMethod.CharacteristicPElimination.SubmoduleDepToAddSubgroup
import P.FixedDegreeWittMethod.CharacteristicPElimination.SubmoduleDepToAddSubgroup2
import P.FixedDegreeWittMethod.CharacteristicPElimination.MemToAddSubgroupDep
import P.FixedDegreeWittMethod.CharacteristicPElimination.DenNum2
import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrix2

namespace Arithmetic.V

open Arithmetic.WittVectorMethod.CharPElimination in
theorem arithmeticSubmoduleMatrix : Arithmetic.WittVectorMethod.RationalPointInProof.BallEtaleSizedIteratesData :=
  denNum (primeCharP_10 arithmeticSubmoduleMatrix_11 castPosOut_2 systemInProof hjDep denNum_5
    arithmeticSubmoduleMatrix_12 denNum_6 denNum_3 denNum_4 denNum_7) primeCharP_9 primeCharP_8
    primeCharP_2 clear

open Arithmetic.WittVectorMethod.ModelSubmoduleCondition in
theorem arithmeticSubmoduleMatrix_15 : Arithmetic.WittVectorMethod.Core.AddSubgroupMatrixCondition_5 := cardKey arithmeticSubmoduleMatrix_8

open Arithmetic.WittVectorMethod.CharPAuxiliary in
theorem primeCharP_7 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], CardCondition_3 p K :=
  fun p _ K _ _ => cardCondition_33 p K (primeArithmetic p) asSumSumInduction (primeArithmetic_4 p) (primeCharP_12 p K)
    (isLtLtSuccSelf p K) (primeCharP_13 p K) (primeCharP_16 p K) (coordBlowupSubst p K) (primeArithmetic_2 p)
    (primeArithmetic_3 p) (primeArithmetic_5 p) (primeArithmetic_6 p) (finrankBoundUniv K) (primeCharP_15 p K)
    (primeCharP_14 p K)

end Arithmetic.V
