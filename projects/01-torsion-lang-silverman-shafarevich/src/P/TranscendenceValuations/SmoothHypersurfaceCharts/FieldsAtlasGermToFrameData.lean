import P.TranscendenceValuations.SmoothHypersurfaceCharts.Count2
import P.TranscendenceValuations.SmoothHypersurfaceCharts.LocLocalTensorTensorData

namespace ProjectiveVarieties.K

structure SmoothHypersurfacesProjectiveData : Prop extends LocLocalTensorTensorData where
  smoothHypersurfaces : SmoothHypersurfaces.CharZeroIsAlgebraicCondition
  intermediateFieldAlgebraicNumbers : SmoothHypersurfaces.DerivationIntermediateFieldCondition
  smoothHypersurfaces_2 : SmoothHypersurfaces.ValuationSubringCondition_3
  smoothHypersurfaces_6 : SmoothHypersurfaces.CharZeroValuationSubringCondition_9
  smoothHypersurfaces_8 : SmoothHypersurfaces.CharZeroAlgebraicClosureCondition_3
  qMemAlgebraMap : ProjectiveVarieties.IsDomainIsNoetherianRingCondition
  projectiveVarieties_4 : ProjectiveVarieties.IntegralClosureCondition
  projectiveVarieties_5 : ProjectiveVarieties.DerivationIsIntegralCondition
  differentiableAtGtTop : ProjectiveVarieties.OpensDifferentiableAtToMulData
  rings : ProjectiveVarieties.CharZeroDerivationCondition
  projectiveVarieties_6 : ProjectiveVarieties.CharZeroIntermediateFieldCondition_4
  toFrameInProof : B.CharZeroAdjoinCondition_4
  vEqZero : UniformBounds.MatrixIsHomogeneousCondition
  valuationIff : UniformBounds.RelativeInequalityAtValuation
  uniformBounds : UniformBounds.UpdateSubringCondition
  uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition
  rel : UniformBounds.MvPolynomialCardCondition
  evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition
  pow : UniformBounds.NumberFieldSubfieldCondition
  eta : UniformBounds.ValuationSubringPolynomialCondition
  existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition
  aevalEqPolynomial : UniformBounds.SubmoduleAnalyticOnNhdCondition
  uniformBounds_20 : UniformBounds.IsTranscendenceBasisOverCondition
  subMembership : UniformBounds.SubringSubCondition
  uniformBounds_4 : UniformBounds.SubmoduleSubalgebraCondition
  uniformBounds_49 : UniformBounds.ValuationSubringOverCondition_5
  uniformBounds_74 : UniformBounds.SubalgebraAckMembershipCondition_3
  submoduleInProof_192 : submoduleInProof_65.SubalgebraAckMembershipCondition

structure FieldsAtlasGermToFrameData : Prop where
  fields : SmoothHypersurfacesProjectiveData → SubringCondition
  arithmeticInProof_151 : SmoothHypersurfacesProjectiveData → TrdegConditionValuationSubring
  atlas : SmoothHypersurfacesProjectiveData → SubringCondition → GenIndexLocRedData
  hMap_65 : SmoothHypersurfacesProjectiveData → AddSubgroupFinsuppCondition
  hMap_214 : SmoothHypersurfacesProjectiveData → IsAlgebraicValuationSubringCondition_2
  germ : SmoothHypersurfacesProjectiveData → Germ
  hkConstantCoeff : SmoothHypersurfacesProjectiveData → GenIndexLocRedData → AddSubgroupFinsuppCondition → IsAlgebraicValuationSubringCondition_2 → Germ → NumberFieldFinProdFinEquivCondition
  positive : SmoothHypersurfacesProjectiveData → MvPolynomialIsHomogeneousCondition_10
  hMap_239 : SmoothHypersurfacesProjectiveData → MatrixUnivCondition_2
  matrixNeZero : SmoothHypersurfacesProjectiveData → ExpSymSubmoduleValuationSubringData
  hMap_25 : SmoothHypersurfacesProjectiveData → TrdegFinrankCondition
  count : SmoothHypersurfacesProjectiveData → TrdegFinrankCondition → CountImpl
  constants : SmoothHypersurfacesProjectiveData → FlatIntermediateFieldCondition
  restrict : SmoothHypersurfacesProjectiveData → SubringMatrixCondition_2
  hMap_163 : SmoothHypersurfacesProjectiveData → IsAlgebraicAdjoinCondition_2
  hMap_223 : SmoothHypersurfacesProjectiveData → SubmoduleAckMembershipCondition
  hMap_209 : SmoothHypersurfacesProjectiveData → SubringUniformBoundsCondition
  projectiveVarieties_13 : SmoothHypersurfacesProjectiveData → DerivationIsTranscendenceBasis
  diagonal : SmoothHypersurfacesProjectiveData → SubmoduleAckMembershipCondition → SubringUniformBoundsCondition → DerivationIsTranscendenceBasis → NormedAddCommGroupInnerProduct
  contra : SmoothHypersurfacesProjectiveData → DerivationIntermediateFieldCondition_2
  fieldsArithmetic_2 : SmoothHypersurfacesProjectiveData → NumberFieldFinProdFinEquivCondition → MvPolynomialIsHomogeneousCondition_10 → MatrixUnivCondition_2 → ExpSymSubmoduleValuationSubringData → CountImpl → FlatIntermediateFieldCondition → SubringMatrixCondition_2 → IsAlgebraicAdjoinCondition_2 → NormedAddCommGroupInnerProduct → DerivationIntermediateFieldCondition_2 → AlgebraicClosureValuationSubring
  subringCondition_18 : SmoothHypersurfacesProjectiveData → SubringCondition → TrdegConditionValuationSubring → TrdegConditionValuationSubring_2
  hformHchart : SmoothHypersurfacesProjectiveData → SubringCondition → TrdegConditionValuationSubring → NumberFieldMvPolynomialCondition_5
  mvPolynomialCardCarrier_4 : SmoothHypersurfacesProjectiveData → SubringCondition → CharZeroAlgebraicIndependent_4
  hMap_195 : SmoothHypersurfacesProjectiveData → IsAlgebraicAdjoinCondition_2 → AlgebraicClosureValuationSubring → TrdegConditionValuationSubring_2 → NumberFieldMvPolynomialCondition_5 → CharZeroAlgebraicIndependent_4 → SubalgebraIsFractionRingCondition_5
  toFrame : SmoothHypersurfacesProjectiveData → SubalgebraIsFractionRingCondition_5 → CharZeroAdjoinCondition_2

theorem hyperbolicGtAck (o : SmoothHypersurfacesProjectiveData) (q : FieldsAtlasGermToFrameData) : AlgebraicClosureValuationSubring ∧ CharZeroAdjoinCondition_2 :=
  have hFieldsIdentity := q.fields o
  have hArithmeticIdentity_38 := q.arithmeticInProof_151 o
  have hAtlasIdentity := q.atlas o hFieldsIdentity
  have hToFrame_4 := q.hMap_65 o
  have hToFrame_2 := q.hMap_214 o
  have hGermIdentity_2 := q.germ o
  have hToFrame_9 := q.hkConstantCoeff o hAtlasIdentity hToFrame_4 hToFrame_2 hGermIdentity_2
  have hToFrame_7 := q.positive o
  have hToFrame_11 := q.hMap_239 o
  have interInProof := q.matrixNeZero o
  have hToFrame := q.hMap_25 o
  have boundsInProof := q.count o hToFrame
  have hConstantsIdentity := q.constants o
  have kInProof_5 := q.restrict o
  have hToFrame_10 := q.hMap_163 o
  have hToFrame_5 := q.hMap_223 o
  have hToFrame_8 := q.hMap_209 o
  have hDiagonalIdentity_4 := q.diagonal o hToFrame_5 hToFrame_8 (q.projectiveVarieties_13 o)
  have hContraIdentity := q.contra o
  have hFieldsArithmeticIdentity := q.fieldsArithmetic_2 o hToFrame_9 hToFrame_7 hToFrame_11 interInProof boundsInProof hConstantsIdentity kInProof_5 hToFrame_10 hDiagonalIdentity_4 hContraIdentity
  have hSubringConditionIdentity := q.subringCondition_18 o hFieldsIdentity hArithmeticIdentity_38
  have hHformHchartIdentity := q.hformHchart o hFieldsIdentity hArithmeticIdentity_38
  have hToFrame_6 := q.mvPolynomialCardCarrier_4 o hFieldsIdentity
  have hToFrame_3 := q.hMap_195 o hToFrame_10 hFieldsArithmeticIdentity hSubringConditionIdentity hHformHchartIdentity hToFrame_6
  have hToFrameIdentity := q.toFrame o hToFrame_3
  ⟨hFieldsArithmeticIdentity, hToFrameIdentity⟩

end ProjectiveVarieties.K
