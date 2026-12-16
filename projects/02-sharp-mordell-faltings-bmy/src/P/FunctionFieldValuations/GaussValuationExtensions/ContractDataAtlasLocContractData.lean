import P.FunctionFieldValuations.GaussValuationExtensions.Generate
import P.FunctionFieldValuations.ProperModelCharts.RedIdentity

namespace Arithmetic.FunctionFieldValuations

structure ContractData_9 : Prop

structure ContractDataContractData_2 : Prop extends ContractData_9 where
  matrixNeZero : FunctionFieldValuations.ExpSymSubmoduleValuationSubringData

structure ContractData_5 : Prop extends ContractDataContractData_2 where
  comapDistinctLeAevalIdentity : FunctionFieldValuations.PairSpaceCondition_2

structure SmoothHypersurfacesContractData : Prop extends ContractData_5 where
  smoothHypersurfaces_2 : FunctionFieldValuations.ValuationSubringCondition_3

structure ContractData_4 : Prop extends SmoothHypersurfacesContractData where
  isHomogeneousEqEval_2 : FunctionFieldValuations.CharZeroLinearIndependentCondition_2

structure UnivEraseContractData : Prop extends ContractData_4 where
  univErase_3 : FunctionFieldValuations.ValuationSubringSubringCondition

structure CardBoundContractData : Prop extends UnivEraseContractData where
  cardBound : FunctionFieldValuations.UnivFilterCondition

structure BasicContractData : Prop extends CardBoundContractData where
  basic : FunctionFieldValuations.SubSumMatrixCases

structure ClosureContractData : Prop extends BasicContractData where
  closure : FunctionFieldValuations.ValuationSubringIdealCondition_2

structure FrameFrameContractData : Prop extends ClosureContractData where
  frame : FunctionFieldValuations.Frame

structure LatticeContractData : Prop extends FrameFrameContractData where
  lattice : FunctionFieldValuations.ModelSubmoduleCondition

structure DeriveContractData : Prop extends LatticeContractData where
  derive : FunctionFieldValuations.IntermediateFieldAdjoinCondition_3

structure ContractData_6 : Prop extends DeriveContractData where
  contractInProof : FunctionFieldValuations.ValuationSubringDetLogCondition_2

structure ContractDataContractData_3 : Prop extends ContractData_6 where
  contractInProof_2 : FunctionFieldValuations.ValuationSubringDetLogCondition

structure LocalityContractData : Prop extends ContractDataContractData_3 where
  locality : FunctionFieldValuations.ValuationSubringDetLogCondition_3

structure ConnectedContractData : Prop extends LocalityContractData where
  connected : FunctionFieldValuations.MvPolynomialIsPreconnectedCondition

structure SectionsContractData : Prop extends ConnectedContractData where
  sections : FunctionFieldValuations.PrimeSubfieldCondition_3

structure ModelConditionModelConditionData : Prop extends SectionsContractData where
  modelCondition : FunctionFieldValuations.ModelCondition_4

structure ContractData_8 : Prop extends ModelConditionModelConditionData where
  exact : FunctionFieldValuations.ValuationSubringMvPolynomial

structure LiftLiftContractData : Prop extends ContractData_8 where
  lift : FunctionFieldValuations.Lift

structure FiniteContractData : Prop extends LiftLiftContractData where
  finite : FunctionFieldValuations.OrderCoeffCondition

structure ContractData_3 : Prop extends FiniteContractData where
  gEqInl : FunctionFieldValuations.ValuationSubringFintyCondition

structure JoinContractData : Prop extends ContractData_3 where
  join : FunctionFieldValuations.SubTranscendentalCondition

structure ContractData : Prop extends JoinContractData where
  contractInProof_3 : FunctionFieldValuations.ValuationSubringInjectiveCondition

structure ContractContractData : Prop extends ContractData where
  contract : FunctionFieldValuations.ArithmeticAbelianHeightsCondition_15

structure AdjoinIdentityContractData : Prop extends ContractContractData where
  adjoinIdentity : FunctionFieldValuations.EtaleCoordinatesFrameCurParData

structure ContractData_2 : Prop extends AdjoinIdentityContractData where
  finsuppEqAdd : FunctionFieldValuations.ComputableIrreducibleCondition

structure ContractDataContractData : Prop extends ContractData_2 where
  valuationConditionIff : FunctionFieldValuations.MatrixLinearIndependentCondition

structure SignIdentityContractData : Prop extends ContractDataContractData where
  signIdentity : FunctionFieldValuations.AtTopHQCondition

structure GenerateGenerateContractData : Prop extends SignIdentityContractData where
  generate : FunctionFieldValuations.GenerateImpl

structure PointRepContractData : Prop extends GenerateGenerateContractData where
  pointRep : FunctionFieldValuations.DepStdCondition

structure CanonicalContractData : Prop extends PointRepContractData where
  canonical : FunctionFieldValuations.CombCondition

structure ContractData_7 : Prop extends CanonicalContractData where
  contractInProof_4 : FunctionFieldValuations.ValuationSubringSubringCondition_2

structure ContractDataAtlasLocContractData : Prop extends ContractData_7 where
  atlasLoc : FunctionFieldValuations.NumberFieldEqnConditionCondition

end Arithmetic.FunctionFieldValuations
