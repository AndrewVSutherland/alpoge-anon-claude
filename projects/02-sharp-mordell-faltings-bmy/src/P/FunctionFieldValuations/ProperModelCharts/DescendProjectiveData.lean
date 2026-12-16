import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData
import P.FunctionFieldValuations.GaussValuationExtensions.Space

namespace Arithmetic.FunctionFieldValuations

structure ProjectiveProjectiveData : Prop extends ContractDataAtlasLocContractData where
  projective : FunctionFieldValuations.CharZeroOpensCondition

structure CoordBlowupChartRingProjectiveData : Prop extends ProjectiveProjectiveData where
  coordBlowupChartRing : FunctionFieldValuations.UnivAlgebraMapCondition

structure ProjectiveData_2 : Prop extends CoordBlowupChartRingProjectiveData where
  projectiveInProof_6 : FunctionFieldValuations.ValuationSubringDerivationCondition

structure ProjectiveDataProjectiveData : Prop extends ProjectiveData_2 where
  projectiveInProof : FunctionFieldValuations.GeometricallyConnectedCondition

structure ProjectiveData : Prop extends ProjectiveDataProjectiveData where
  projectiveInProof_2 : FunctionFieldValuations.FunctionFieldBaseCondition

structure ProjectiveDataProjectiveData_2 : Prop extends ProjectiveData where
  projectiveInProof_3 : FunctionFieldValuations.SchemeFunctionFieldCondition

structure ProjectiveData_3 : Prop extends ProjectiveDataProjectiveData_2 where
  projectiveInProof_4 : FunctionFieldValuations.ValuationBoundCondition_3

structure ProjectiveDataProjectiveData_3 : Prop extends ProjectiveData_3 where
  projectiveInProof_5 : FunctionFieldValuations.CharZeroSmoothCurveCondition

structure AckGtProjectiveData : Prop extends ProjectiveDataProjectiveData_3 where
  ackGt_2 : FunctionFieldValuations.InjectiveElimCondition

structure SpecialiseProjectiveData : Prop extends AckGtProjectiveData where
  specialiseImpl : FunctionFieldValuations.CharZeroAlgebraicClosureCondition

structure ReduceProjectiveData : Prop extends SpecialiseProjectiveData where
  reduce : FunctionFieldValuations.NumberFieldFinrankCondition_12

structure SpecIdentityFilterConditionData : Prop extends ReduceProjectiveData where
  specIdentity : FunctionFieldValuations.FilterCondition

structure DescendProjectiveData : Prop extends SpecIdentityFilterConditionData where
  descend : FunctionFieldValuations.CharZeroTrdegCondition_2

end Arithmetic.FunctionFieldValuations
