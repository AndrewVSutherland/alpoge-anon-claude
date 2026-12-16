import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition
import P.NumberFieldHouses.HouseAndTraceBounds.HouseDegree
import P.GaussianGeometryMethod.LiftsAndGenerators.NumberFieldOrderReductionCondition

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

def HeightTransferCondition_5 : Prop := NumberFieldCondition_3 → ArithmeticAllDegreesFormCondition_12 → TypCondition_2 → SubmoduleDecCondition → SubmoduleSubgroupEquivCondition
def HeightTransferCondition_21 : Prop := NumberFieldCondition_3 → TypCondition_2 → SubmoduleDecCondition → SubmoduleFamCondition → SubmoduleSubgroupEquivCondition → BaseLiftCondition
def HeightTransferCondition_25 : Prop := NumberFieldCondition_3 → HeightTransferImpl → SubmoduleFamCondition → SubmoduleCondition_15 → SubmoduleSubgroupEquivCondition → BoundedDegreeCondition
def TypConditionCardConditionCondition : Prop := NumberFieldCondition_3 → NumberFieldExpCondition_2 → TypCondition_2 → SubmoduleDecCondition → SubmoduleFamCondition → PminInjectiveCondition → MetricSpaceDistCondition → SubmoduleSubgroupEquivCondition →
  ElimLogCondition
def TypConditionCardConditionCondition_3 : Prop := NumberFieldCondition_3 → ArithmeticAllDegreesFormCondition_12 → TypCondition_2 → SubmoduleDecCondition → SubmoduleFamCondition → SubmoduleCardCondition_7 → SubmoduleSubgroupEquivCondition → CardCondition_9
def CardConditionCondition_6 : Prop := NumberFieldCondition_3 → SubmoduleDecCondition → SubmoduleFamCondition → SubmoduleElimCondition → SubmoduleSubgroupEquivCondition → ElimLogCondition_2
def TypConditionCondition : Prop := ArithmeticAllDegreesFormCondition_7 → NumberFieldDifferentIdealCondition → NumberFieldFinrankCondition_75 → NormedAddCommGroupInnerProduct_5 → NumberFieldCondition_7
def TypConditionCondition_7 : Prop := RankInjOnCondition
def TypConditionCondition_2 : Prop := RankInjOnCondition → MatrixMatrixConditionCondition
def TypConditionCondition_3 : Prop := TypCondition_2 → RankInjOnCondition → SubmoduleIsUnitCondition
def TypConditionCondition_8 : Prop := TypCondition_2 → RankInjOnCondition → TopBotCondition_4
def TypConditionCondition_4 : Prop := SubmoduleFamCondition → TopBotCondition_3
def TypConditionCondition_10 : Prop := NumberFieldCondition_3 → SubmoduleTopCondition → RankInjOnCondition → SubmoduleTopCondition_3
def TypConditionCondition_9 : Prop := NumberFieldCondition_3 → NumberFieldExpCondition_2 → SubmoduleDecCondition → SubmoduleFamCondition → SubmoduleFamCondition_2 → ArithmeticAllDegreesFormCondition_12 → SubmoduleIsUnitCondition →
  SubmoduleTopCondition_3 →
  SubmoduleTopCondition_2
def TypConditionCondition_6 : Prop := PrimesSubgroupEquivCondition_2
def TypConditionCondition_5 : Prop := NumberFieldCondition_3 → NumberFieldExpCondition_2 → TypCondition_2 → SubmoduleDecCondition → SubmoduleFamCondition → SubmoduleFamCondition_2 → ArithmeticAllDegreesFormCondition_12 →
  MetricSpaceDistCondition → SubmoduleSubgroupEquivCondition → RankInjOnCondition → TopBotCondition_4 → SubmoduleTopCondition_3 → SubmoduleTopCondition_2 → PrimesSubgroupEquivCondition_2 →
  TopBotCondition_2
def CardConditionCondition_15 : Prop := NumberFieldCondition_3 → NumberFieldExpCondition_2 → SubmoduleDecCondition → SubmoduleFamCondition → SubmoduleFamCondition_2 → ArithmeticAllDegreesFormCondition_12 → SubmoduleSubgroupEquivCondition →
  RankInjOnCondition → SubmoduleIsUnitCondition → SubmoduleTopCondition_3 → SubmoduleTopCondition_2 → PrimesSubgroupEquivCondition_2 →
  BoundedDegreeCondition_5
def CardConditionCondition_12 : Prop := NumberFieldCondition_3 → SubmoduleDecCondition → SubmoduleFamCondition → SubmoduleSubgroupEquivCondition → BaseLiftCondition → BoundedDegreeCondition → RankInjOnCondition → MatrixMatrixConditionCondition →
  MatrixConditionCondition_2
def CardConditionCondition_13 : Prop := NumberFieldExpCondition_2 → BaseLiftCondition → CardCondition_9 → RankInjOnCondition → TopBotCondition_3 → BoundedDegreeCondition_5 → MatrixConditionCondition_2 → BaseCardCondition
def CardConditionCondition_9 : Prop := BaseLiftCondition → BoundedDegreeCondition → ElimLogCondition → CardCondition_9 → ElimLogCondition_2 → LiftSingleCondition
def CardConditionHeightTransferCondition_3 : Prop := BaseLiftCondition → LiftSingleCondition → CardMembershipBaseCondition
def CardConditionHeightTransferCondition_4 : Prop := BaseLiftCondition → RankInjOnCondition → TopBotCondition_3 → TopBotCondition_2 → MatrixConditionCondition_2 → CardSubmoduleIdentityCondition
def CardConditionHeightTransferCondition_2 : Prop := CardSubmoduleIdentityCondition → BaseCardCondition → MatrixConditionCondition_2 → SubmoduleIdentityPhaseCondition
def CardConditionHeightTransferCondition_5 : Prop := BaseCardCondition → MatrixConditionCondition_2 → CardCondition_58
def CardConditionHeightTransferCondition : Prop := ArithmeticAllDegreesFormCondition_7 → NumberFieldExpCondition_2 → RankInjOnCondition → TopBotCondition_3 → BoundedDegreeCondition_5 → BaseCardCondition → SubmoduleIdentityPhaseCondition → CardCondition_58 →
  MatrixConditionCondition_2 → CardCondition_17
def HeightTransferDepConditionCondition_4 : Prop := HeightTransferImpl → ArithmeticCondition_8
def HeightTransferDepConditionCondition_3 : Prop := NumberFieldCondition_3 → HeightTransferImpl → TypCondition_2 → SubmoduleDecCondition → SubmoduleLocCondition_2 → ArithmeticCondition_8 → ArithmeticCondition_7
def DepConditionCondition_25 : Prop := DepMatrixDepCondition
def DepConditionCondition_27 : Prop := NumberFieldCondition_3 → TypCondition_2 → ArithmeticCondition_7 → DepMatrixDepCondition → SubmoduleLocCondition
def DepConditionCondition_11 : Prop := ArithmeticCondition_7 → DepMatrixDepCondition → DepCondition_10
def ArithmeticConditionTypCondition_2 : Prop := SubmoduleFamCondition → SubmoduleCardCondition_5
def ArithmeticConditionTypCondition : Prop := NumberFieldCondition_3 → ArithmeticAllDegreesFormCondition_12 → SubmoduleDecCondition → SubmoduleFamCondition_2 → ArithmeticCondition_8 → FamDistCondition
def HeightTransferCondition_6 : Prop := PrimesLocCondition
def HeightTransferCondition_7 : Prop := NumberFieldCondition_3 → TypCondition_2 → SubmoduleDecCondition → SubmoduleCardCondition_7 → DepMatrixDepCondition → StdSubmoduleCondition
def HeightTransferCondition_24 : Prop := NumberFieldCondition_3 → NumberFieldExpCondition_2 → SubmoduleDecCondition → SubmoduleTopCondition → SubmoduleSubgroupEquivCondition_3
def HeightTransferDepConditionCondition_2 : Prop := NumberFieldCondition_3 → NumberFieldExpCondition_2 → ArithmeticCondition_7 → DepMatrixDepCondition → SubmoduleCardCondition_5 → FamDistCondition → SubmoduleSubgroupEquivCondition_3 → StdLogCondition
def HeightTransferDepConditionCondition_6 : Prop := NumberFieldCondition_3 → HeightTransferImpl → TypCondition_2 → SubmoduleDecCondition → ArithmeticCondition_8 → SubmoduleSubgroupEquivCondition_2
def DepConditionCondition : Prop := ArithmeticCondition_8 → ArithmeticCondition_7 → SubmoduleCardCondition_5 → FamDistCondition → SubmoduleSubgroupEquivCondition_2 → SubmoduleCardCondition
def DepConditionHeightTransferCondition : Prop := PrimesSubCondition_2
def DepConditionHeightTransferCondition_7 : Prop := PrimesSubgroupEquivCondition
def DepConditionHeightTransferCondition_3 : Prop := DepCondition_3
def DepConditionHeightTransferCondition_6 : Prop := DepCondition_3 → DepCondition_4
def DepConditionHeightTransferCondition_5 : Prop := ArithmeticAllDegreesFormCondition_12 → DepCondition_3 → DepCondition_5
def DepConditionHeightTransferCondition_4 : Prop := ArithmeticAllDegreesFormCondition_12 → DepCondition_3 → DepCondition_5 → DepCondition_8
def DepConditionHeightTransferCondition_2 : Prop := DepCondition_3 → StdSubmoduleCondition → SubmoduleLocCondition → SubmoduleCardCondition → DepStdCondition_4
def HeightTransferDepConditionCondition : Prop := NumberFieldCondition_3 → HeightTransferImpl → DepCondition_3 → ArithmeticCondition_8 → StdLogCondition → DepStdCondition
def DepConditionCondition_10 : Prop := DepCondition_3 → PrimesLocCondition → DepPrimesCondition
def DepConditionCondition_9 : Prop := DepCondition_3 → DepCondition_5 → ArithmeticCondition_7 → SubmoduleCardCondition_5 → FamDistCondition → PrimesLocCondition → DepPrimesCondition → DepPrimesCondition_4
def DepConditionCondition_6 : Prop := NumberFieldCondition_3 → NeZeroSubmoduleCondition_13 → DepCondition_3 → DepCondition_4 → SubmoduleCardCondition_5 → DepPrimesCondition_2
def DepConditionCondition_28 : Prop := PlaceMatrixCondition → DepCondition_5 → ExplicitInequalitiesCondition
def DepConditionCondition_17 : Prop := DepPrimesCondition_4 → ExplicitInequalitiesCondition → DepPrimesCondition_5
def DepConditionCondition_4 : Prop := SubmoduleSubgroupEquivCondition_11 → SubgroupEquivCondition_2 → ArithmeticCondition_8 → DepPrimesCondition_4 → DepPrimesCondition_2 → DepPrimesCondition_5 → DepPrimesCondition_3
def DepConditionCondition_7 : Prop := DepCondition_3 → DepCondition_5 → DepCondition_8 → SubmoduleLocCondition → SubmoduleCardCondition_5 → FamDistCondition → DepPrimesCondition_7
def DepConditionCondition_2 : Prop := DepCondition_3 → DepCondition_4 → SubmoduleCardCondition_5 → DepPrimesCondition_4 → DepPrimesCondition_9
def DepConditionCondition_5 : Prop := DepCondition_3 → DepCondition_5 → ArithmeticCondition_7 → SubmoduleCardCondition_5 → FamDistCondition → DepPrimesCondition_6
def DepConditionCondition_8 : Prop := DepCondition_3 → ArithmeticCondition_7 → DepMatrixDepCondition → SubmoduleCardCondition_5 → FamDistCondition → DepPrimesCondition_8
def DepConditionCondition_3 : Prop := DepCondition_3 → DepCondition_4 → SubmoduleCardCondition_5 → DepPrimesCondition_10
def DepConditionCondition_14 : Prop := TypCondition_2 → DepMatrixDepCondition → DepSpecialisesElimCondition
def DepConditionCondition_13 : Prop := SubmoduleLocCondition_2 → DepCondition_3 → DepCondition_5 → ArithmeticCondition_8 → ArithmeticCondition_7 → SubmoduleCardCondition_5 → FamDistCondition → DepMatrixCondition_3
def DepConditionCondition_12 : Prop := SubmoduleLocCondition_2 → ArithmeticCondition_8 → ArithmeticCondition_7 → DepMatrixCondition_4
def DepConditionCondition_20 : Prop := DepCondition_3 → DepCondition_5 → StdSubmoduleCondition → ArithmeticCondition_7 → SubmoduleCardCondition_5 → FamDistCondition → ArithmeticCondition_8 → DepMatrixCondition_4 → DepStdCondition_5
def DepConditionCondition_15 : Prop := NumberFieldCondition_3 → TypCondition_2 → SubmoduleDecCondition → ArithmeticCondition_8 → DepCondition_7
def DepConditionCondition_19 : Prop := NumberFieldCondition_3 → DepSubCondition_2
def DepConditionCondition_26 : Prop := NumberFieldCondition_3 → DepCondition_3 → SubmoduleCardCondition_5 → DepSubCondition_2 → DepSubCondition
def DepConditionCondition_21 : Prop := ArithmeticCondition_7 → DepMatrixDepCondition → DepCondition_10 → DepCondition_7 → DepSubCondition_2 → DepSubgroupEquivCondition
def DepConditionCondition_22 : Prop := NumberFieldCondition_3 → DepSpecialisesElimCondition → DepSubCondition → DepSubgroupEquivCondition → DepForAllDataCondition
def DepConditionCondition_23 : Prop := SubmoduleLocCondition_2 → ArithmeticCondition_8 → ArithmeticCondition_7 → DepForAllDataCondition → PrimesSubCondition_2 → DepIntegralIdentityCondition
def DepConditionCondition_16 : Prop := ArithmeticAllDegreesFormCondition_12 → DepCondition_3 → ArithmeticCondition_7 → DepMatrixDepCondition → SubmoduleCardCondition_5 → FamDistCondition → DepDistCondition
def DepConditionCondition_18 : Prop := SubmoduleLocCondition_2 → ArithmeticCondition_8 → DepMatrixDepCondition → DepForAllDataCondition → DepCondition_9
def DepConditionLiouvilleCondition_3 : Prop := DepMatrixDepCondition → DepSubCondition → DepSubgroupEquivCondition → DepDepConditionCondition
def DepConditionLiouvilleCondition_6 : Prop := NumberFieldExpCondition_2 → ArithmeticCondition_8 → ArithmeticCondition_7 → DepMatrixDepCondition → DepCondition_10 → SubmoduleSubgroupEquivCondition_3 → DepMatrixCondition_3 →
  DepCondition_7 → DepSubCondition → DepSubgroupEquivCondition →
  ToBlocksCondition
def DepConditionLiouvilleCondition_4 : Prop := DepCondition_3 → ArithmeticCondition_7 → DepMatrixDepCondition → DepCondition_10 → SubmoduleCardCondition_5 → FamDistCondition → PrimesSubgroupEquivCondition → DepForAllDataCondition →
  DepIntegralIdentityCondition → DepDistCondition →
  Liouville
def DepConditionLiouvilleCondition : Prop := NumberFieldCondition_3 → NumberFieldExpCondition_2 → DepCondition_3 → SubmoduleCardCondition_5 → DepSubCondition → DepSubgroupEquivCondition → NumberFieldFinrankCondition
def DepConditionLiouvilleCondition_9 : Prop := OrderReductionHypothesesDepCondition
def DepConditionLiouvilleCondition_2 : Prop := ArithmeticAllDegreesFormCondition_7 → NumberFieldExpCondition_2 → DepStdCondition_2
def DepConditionLiouvilleCondition_8 : Prop := NumberFieldExpCondition_2 → OrderReductionHypothesesDepCondition → DepOrderReductionHypothesesCondition
def DepConditionLiouvilleCondition_5 : Prop := DepMatrixDepCondition → DepMatrixCondition_2
def DepConditionLiouvilleCondition_7 : Prop := OrderReductionHypothesesDepCondition → DepStdCondition_2 → DepMatrixCondition_2 → DepStdCondition_3 → DepStdCondition_5 → DepCondition_9 →
  DepDepConditionCondition → ToBlocksCondition → Liouville → NumberFieldFinrankCondition → DepOrderReductionHypothesesCondition →
  StdOrderReductionHypothesesCondition
def SubmoduleConditionCondition_14 : Prop := NumberFieldLogFinrankCondition_2
def ArithmeticAllDegreesFormCondition_19 : Prop := CardMembershipCardCondition → ContainsSpecialLinearCardCondition_10
def ArithmeticAllDegreesFormCondition_21 : Prop := LamExpCondition
def CardConditionCondition_10 : Prop := LamExpCondition → SubmoduleCondition_19
def ArithmeticAllDegreesFormCondition_51 : Prop := NumberFieldPrimesCondition → ContainsSpecialLinearCardCondition_10 → LamExpCondition → SubmoduleInsertRangeCondition
def CardConditionCondition_8 : Prop := LamExpCondition → SubmoduleCondition_19 → SubmoduleInsertRangeCondition → CardMembershipBaseCondition → SubmoduleCondition_21
def ArithmeticAllDegreesFormCondition_36 : Prop := NumberFieldExpCondition_2 → LamExpCondition → LogFinrankSubmoduleCondition
def ArithmeticAllDegreesFormCondition_46 : Prop := NumberFieldCondition_3 → NumberFieldExpCondition_2 → SubmoduleDecCondition → CardCondition_17 → LamExpCondition → SubmoduleCondition_19 → SubmoduleCondition_21 →
  LogFinrankSubmoduleCondition_2

structure BirationalData : Prop where
  finish : HeightTransferCondition_5
  liouvilleInProof_54 : HeightTransferCondition_21
  liouvilleInProof_50 : HeightTransferCondition_25
  liouvilleInProof_65 : TypConditionCardConditionCondition
  liouvilleInProof_70 : TypConditionCardConditionCondition_3
  liouvilleInProof_47 : CardConditionCondition_6
  liouvilleInProof_53 : TypConditionCondition
  codeEquivFin : TypConditionCondition_7
  liouvilleInProof_68 : TypConditionCondition_2
  swapAt : TypConditionCondition_3
  liouvilleInProof_58 : TypConditionCondition_8
  hflatCharZero : TypConditionCondition_4
  liouvilleInProof_66 : TypConditionCondition_10
  liouvilleInProof_69 : TypConditionCondition_9
  liouvilleInProof_31 : TypConditionCondition_6
  hMap_30 : TypConditionCondition_5
  liouvilleInProof_64 : CardConditionCondition_15
  liouvilleInProof_51 : CardConditionCondition_12
  liouvilleInProof_55 : CardConditionCondition_13
  liouvilleInProof_61 : CardConditionCondition_9
  liouvilleInProof_46 : CardConditionHeightTransferCondition_3
  liouvilleInProof_62 : CardConditionHeightTransferCondition_4
  liouvilleInProof_60 : CardConditionHeightTransferCondition_2
  liouvilleInProof_79 : CardConditionHeightTransferCondition_5
  liouvilleInProof_56 : CardConditionHeightTransferCondition
  depInd : SubmoduleSubgroupEquivCondition_10
  existsDisjointRenaming : NeZeroSubmoduleCondition_13
  liouvilleInProof_81 : HeightTransferCondition_56
  liouvilleInProof_82 : HeightTransferCondition_53
  liouvilleInProof_80 : HeightTransferCondition_55
  liouvilleInProof_83 : HeightTransferCondition_54
  arithmeticCondition : HeightTransferDepConditionCondition_4
  liouvilleInProof_2 : HeightTransferDepConditionCondition_3
  liouvilleInProof_6 : DepConditionCondition_25
  liouvilleInProof_26 : DepConditionCondition_27
  liouvilleInProof_9 : DepConditionCondition_11
  liouvilleInProof_5 : ArithmeticConditionTypCondition_2
  liouvilleInProof_3 : ArithmeticConditionTypCondition
  liouvilleInProof_13 : HeightTransferCondition_6
  liouvilleInProof_45 : HeightTransferCondition_7
  liouvilleInProof_29 : HeightTransferCondition_24
  liouvilleInProof_17 : HeightTransferDepConditionCondition_2
  liouvilleInProof_67 : HeightTransferDepConditionCondition_6
  existsMatrixDiagonal : DepConditionCondition
  upperBound : DepConditionHeightTransferCondition
  linearIndependentFintypeCardLe : DepConditionHeightTransferCondition_7
  liouvilleInProof : DepConditionHeightTransferCondition_3
  liouvilleInProof_38 : DepConditionHeightTransferCondition_6
  liouvilleInProof_4 : DepConditionHeightTransferCondition_5
  liouvilleInProof_12 : DepConditionHeightTransferCondition_4
  liouvilleInProof_41 : DepConditionHeightTransferCondition_2
  pointRep : HeightTransferDepConditionCondition
  liouvilleInProof_14 : DepConditionCondition_10
  liouvilleInProof_15 : DepConditionCondition_9
  liouvilleInProof_11 : DepConditionCondition_6
  denDom : DepConditionCondition_28
  liouvilleInProof_16 : DepConditionCondition_17
  liouvilleInProof_40 : DepConditionCondition_4
  liouvilleInProof_42 : DepConditionCondition_7
  liouvilleInProof_36 : DepConditionCondition_2
  liouvilleInProof_34 : DepConditionCondition_5
  liouvilleInProof_39 : DepConditionCondition_8
  liouvilleInProof_37 : DepConditionCondition_3
  liouvilleInProof_32 : DepConditionCondition_14
  liouvilleInProof_19 : DepConditionCondition_13
  liouvilleInProof_33 : DepConditionCondition_12
  liouvilleInProof_22 : DepConditionCondition_20
  liouvilleInProof_20 : DepConditionCondition_15
  liouvilleInProof_35 : DepConditionCondition_19
  liouvilleInProof_8 : DepConditionCondition_26
  liouvilleInProof_7 : DepConditionCondition_21
  liouvilleInProof_10 : DepConditionCondition_22
  liouvilleInProof_21 : DepConditionCondition_23
  corner : DepConditionCondition_16
  liouvilleInProof_23 : DepConditionCondition_18
  liouvilleInProof_27 : DepConditionLiouvilleCondition_3
  congruence : DepConditionLiouvilleCondition_6
  liouville : DepConditionLiouvilleCondition_4
  reduction : DepConditionLiouvilleCondition
  liouvilleInProof_28 : DepConditionLiouvilleCondition_9
  othersInProof : DepConditionLiouvilleCondition_2
  liouvilleInProof_24 : DepConditionLiouvilleCondition_8
  liouvilleInProof_25 : DepConditionLiouvilleCondition_5
  liouvilleInProof_43 : DepConditionLiouvilleCondition_7
  liouvilleInProof_52 : SubmoduleConditionCondition_14
  liouvilleInProof_18 : ArithmeticAllDegreesFormCondition_19
  liouvilleInProof_30 : ArithmeticAllDegreesFormCondition_21
  liouvilleInProof_57 : CardConditionCondition_10
  liouvilleInProof_63 : ArithmeticAllDegreesFormCondition_51
  liouvilleInProof_49 : CardConditionCondition_8
  liouvilleInProof_48 : ArithmeticAllDegreesFormCondition_36
  liouvilleInProof_59 : ArithmeticAllDegreesFormCondition_46

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
