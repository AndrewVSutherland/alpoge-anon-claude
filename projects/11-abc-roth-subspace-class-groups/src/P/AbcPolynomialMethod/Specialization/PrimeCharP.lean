import P.AbcPolynomialMethod.WittCoordinatePolynomials.HGGIndepHspanHsize
import P.AbcPolynomialMethod.Specialization.ArithmeticSubmoduleMatrix
import P.AbcPolynomialMethod.Specialization.CardKey
import P.AbcPolynomialMethod.WittTaylorShifts.PrimeCharP5

namespace ExplicitBounds

theorem denNumHjDep : SharpInequalityReduction.PrimeCharPCondition_47 :=
  WittVectorCharPTheory.hGGIndepHspanHsize

theorem coreInProof_67 : AddSubgroupMatrixCondition_5 :=
  ExplicitBounds.cardKey ExplicitBounds.arithmeticSubmoduleMatrix_8

theorem primeCharP_7 :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
      SharpInequalityReduction.CardMvPolynomialCondition_14 p K :=
  PrimeCharPCondition_6.primeCharP_3

end ExplicitBounds
