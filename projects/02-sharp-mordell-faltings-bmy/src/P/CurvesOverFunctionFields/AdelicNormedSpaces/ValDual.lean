import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight

namespace Arithmetic.FunctionFieldCurves.Pair

theorem valDual (h1 : BirationalLiftConditionCondition_2) (h2 : BirationalLiftConditionCondition) (h3 : LiftCondition) (h4 : TowerConstantsCondition_4) (h5 : TowerConstantsCondition) (h6Impl : TowerConstantsFinrankCondition_3)
    (h7 : TowerConstantsFinrankCondition) (h8Impl : TowerConstantsFinrankCondition_2) (h9Impl : FinrankConditionCutOutInWeight_8) (h10Impl : FinrankConditionCutOutInWeight_2) (g : FinrankConditionCutOutInWeight) (h12 : FinrankConditionCutOutInWeight_3) (h13 : CutOutInWeightFinrankCondition)
    (depCondition_6 : FinrankConditionCutOutInWeight_4) (depInProof_131 : FinrankConditionCutOutInWeight_7) (expInProof_148 : FinrankConditionCutOutInWeight_6) (depInProof_132 : FinrankConditionCutOutInWeight_5) (memComplSingletonIff_4 : DualCutOutInWeightCondition) (memComplSingletonIff_6 : CutOutInWeightPositivityCondition)
    (memComplSingletonIff : PositivityCountCondition) (c : CardInjectiveSupportMonomialPrimes) (a : NormValuationMeanVData) (b : GenusConditionSubmoduleCondition) (p : FrameDerivationCondition) (s : PositivityImpl) (n : CountImpl) : Core :=
  have pl := depInProof_131 a g (depCondition_6 a)
  have subringInProof_22 := expInProof_148 a (h12 c a) (h13 a) (depCondition_6 a) pl
  memComplSingletonIff c a b s n (h9Impl c (h3 c (h2 c (h1 c))) (h4 c) (h8Impl c (h5 c) (h6Impl c) (h7 c))) (h10Impl c) (h12 c a) (h13 a) (depCondition_6 a) subringInProof_22
    (depInProof_132 a g (h12 c a) (h13 a) (depCondition_6 a) pl subringInProof_22) (memComplSingletonIff_4 c p) (memComplSingletonIff_6 c a b g (h13 a) (depCondition_6 a) pl subringInProof_22)

end Arithmetic.FunctionFieldCurves.Pair
