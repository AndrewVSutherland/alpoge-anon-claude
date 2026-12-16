import P.TranscendenceValuations.SmoothHypersurfaceCharts.Local3

namespace ProjectiveVarieties.K

structure LocLocalExtendTensorData : Prop where
  loc : LocalImpl
  tensorInProof_9 : MatrixArithmeticActionCondition
  localInProof_5 : LocalImpl → SubmoduleBddAboveCondition
  tensorInProof_13 : FiniteDimensionalSubmoduleCondition
  extend : LocalImpl → SubmoduleBddAboveCondition → FiniteDimensionalSubmoduleCondition → SpaceAnalyticAtCondition
  existsCard_2 : ProjectiveVarietiesCondition_28
  matrixInr : MatrixArithmeticActionCondition → ProjectiveVarietiesCondition_28 → IsAlgClosedMatrixCondition_3
  sBound_15 : ValuationSubringMatrixCondition
  hMap_234 : MatrixArithmeticActionCondition → ValuationSubringMatrixCondition → ValuationSubringMatrixCondition_5
  tensorInProof_11 : MatrixMvPolynomialCondition_20
  invariant : MatrixArithmeticActionCondition → ValuationSubringMatrixCondition_5 → MatrixMvPolynomialCondition_20 → AddSubmonoidEuclideanSpaceCondition
  localInProof_4 : LocalImpl → MatrixArithmeticActionCondition → SubmoduleBddAboveCondition → MvPolynomialCharZeroCondition_4
  tensor : MatrixArithmeticActionCondition → SpaceAnalyticAtCondition → IsAlgClosedMatrixCondition_3 → AddSubmonoidEuclideanSpaceCondition → MvPolynomialCharZeroCondition_4 → ProjectiveVarietiesCondition_11
  split : LocalImpl → SubmoduleBddAboveCondition → FiniteDimensionalSubmoduleCondition → ArithmeticCondition

structure LocLocalTensorTensorData : Prop where
  loc : LocalImpl
  tensorInProof_9 : MatrixArithmeticActionCondition
  localInProof_5 : SubmoduleBddAboveCondition
  tensor : ProjectiveVarietiesCondition_11
  split : ArithmeticCondition

theorem locExtend (q : LocLocalExtendTensorData) : LocLocalTensorTensorData :=
  have iSupConstZero_2 := q.loc
  have hTensorIdentity_2 := q.tensorInProof_9
  have hLocalIdentity_2 := q.localInProof_5 iSupConstZero_2
  have hTensorIdentity_5 := q.tensorInProof_13
  have searchInProof_14 := q.extend iSupConstZero_2 hLocalIdentity_2 hTensorIdentity_5
  have hExistsCardIdentity := q.existsCard_2
  have hMatrixInrIdentity := q.matrixInr hTensorIdentity_2 hExistsCardIdentity
  have hSBoundIdentity_2 := q.sBound_15
  have hTensor := q.hMap_234 hTensorIdentity_2 hSBoundIdentity_2
  have hTensorIdentity_3 := q.tensorInProof_11
  have hInvariantIdentity := q.invariant hTensorIdentity_2 hTensor hTensorIdentity_3
  have hLocalIdentity := q.localInProof_4 iSupConstZero_2 hTensorIdentity_2 hLocalIdentity_2
  have hTensorIdentity_4 := q.tensor hTensorIdentity_2 searchInProof_14 hMatrixInrIdentity hInvariantIdentity hLocalIdentity
  have hRootInProof_3 := q.split iSupConstZero_2 hLocalIdentity_2 hTensorIdentity_5
  ⟨iSupConstZero_2, hTensorIdentity_2, hLocalIdentity_2, hTensorIdentity_4, hRootInProof_3⟩

end ProjectiveVarieties.K
