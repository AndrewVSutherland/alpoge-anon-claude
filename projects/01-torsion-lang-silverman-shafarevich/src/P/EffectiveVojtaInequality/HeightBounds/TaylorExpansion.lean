import P.EffectiveVojtaInequality.HeightBounds.TaylorExpansion2
import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharP
import P.EffectiveVojtaInequality.DegreeOneTransfer.LeSelfPowNatAbs
import P.EffectiveVojtaInequality.WittTaylorExpansion.FamilyTaylorNatDegree
import P.FixedDegreeWittMethod.BlowupSubstitution.GenHunitFamily

namespace Arithmetic
open AbcStatement

theorem V.taylorExpansion_2 : V.SideConditionFramesCondition :=
  V.FinitePlaceCoreTheory.genHunitFamily V.primeCharP_7 (V.WittTaylorExpansion.familyTaylorNatDegree V.arithmeticSubmoduleMatrix)

theorem V.evalDistinctElim : V.MatrixDetNumberFieldCondition Set.univ := V.univInProof_20 V.DegreeOneTransfer.leSelfPowNatAbs V.taylorExpansion_2

theorem taylorExpansion_5 : PairCondition_4 := V.taylorExpansion_5 V.DegreeOneTransfer.leSelfPowNatAbs V.taylorExpansion_2

theorem taylorExpansion_4 : PairCondition_2 := V.taylorExpansion_4 V.DegreeOneTransfer.leSelfPowNatAbs V.taylorExpansion_2

theorem taylorExpansion : IsCMConditionCurvesCondition := V.taylorExpansion V.DegreeOneTransfer.leSelfPowNatAbs V.taylorExpansion_2

theorem taylorExpansion_6 : MvPolynomialIsHomogeneousCondition_15 := V.taylorExpansion_6 V.DegreeOneTransfer.leSelfPowNatAbs V.taylorExpansion_2

theorem taylorExpansion_3 : NumberFieldMvPolynomialCondition_32 := V.taylorExpansion_3 V.DegreeOneTransfer.leSelfPowNatAbs V.taylorExpansion_2

end Arithmetic
