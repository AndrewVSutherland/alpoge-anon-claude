import P.ShafarevichVarieties.GeneralTypeCase.CharZeroIsAlgClosureCondition2

open SmoothHypersurfaces ProjectiveVarieties.B

namespace ProjectiveVarieties.D

structure SmoothHypersurfacesBGtSummandData : Prop extends CramerGeneratesSolutionsGlobalData where
  hMap_18 : IsLocalRingIsHomogeneousCondition
  smoothHypersurfaces_7 : SmoothHypersurfaces.CharZeroIntermediateFieldCondition_21
  bGt : W.ModelCondition
  modelCondition_3 : W.IsAlgClosedResidueFieldCondition

structure IdealIdentitySummandData : Prop extends RingsProductRootAdaptData where
  effectiveInProof_6 : CharZeroDerivationCondition_7
  summandInProof_3 : ProjectiveVarietiesCondition_10
  effectiveInProof : CharZeroIsHomogeneousCondition_2
  effectiveInProof_2 : CharZeroInrBoundCondition
  summandInProof_4 : MvPolynomialAevalCondition_22
  idealIdentity_8 : CharZeroTrdegCondition
  summandInProof : IsAlgClosedIsHomogeneousCondition_2
  summandInProof_2 : CharZeroIsAlgClosureCondition_2

structure SummandContentProperSummandData : Prop where
  hMap_159 : SmoothHypersurfacesBGtSummandData → CharZeroNumberFieldCondition → CharZeroIntermediateFieldCondition_18 → CharZeroMvPolynomialCondition_22
  hMap_219 : SmoothHypersurfacesBGtSummandData → MvPolynomialMatrixInlCondition
  hMap_206 : SmoothHypersurfacesBGtSummandData → CharZeroAdjoinCondition_6
  hMap_240 : SmoothHypersurfacesBGtSummandData → CharZeroAdjoinCondition_6 → CharZeroAdjoinCondition_3
  summand : SmoothHypersurfacesBGtSummandData → ValuationSubringIdealCondition_3
  content : SmoothHypersurfacesBGtSummandData → ValuationSubringIdealCondition_3 → IsPrimeIsHomogeneousCondition
  proper : SmoothHypersurfacesBGtSummandData → IsCompactDomainCondition
  hMap_220 : SmoothHypersurfacesBGtSummandData → IsCompactDomainCondition → SubmoduleSpanCondition_23
  hMap_245 : SmoothHypersurfacesBGtSummandData → IdealIsSmoothCondition
  hMap_233 : SmoothHypersurfacesBGtSummandData → ValuationSubringIdealCondition_3 → IsHomogeneousInrBoundCondition_2
  hMap_201 : SmoothHypersurfacesBGtSummandData → IsPrimeIsHomogeneousCondition → IsCompactDomainCondition → IdealIsSmoothCondition → IsHomogeneousInrBoundCondition
  hMap_242 : SmoothHypersurfacesBGtSummandData → ValuationSubringIdealCondition_3 → SubmoduleSpanCondition_23 → IdealIsSmoothCondition → IsHomogeneousInrBoundCondition_2 → IsHomogeneousInrBoundCondition → CharZeroIdealCondition_6
  inrIdentity : SmoothHypersurfacesBGtSummandData → MvPolynomialMatrixInlCondition → MvPolynomialCharZeroCondition_3
  hMap_207 : SmoothHypersurfacesBGtSummandData → CharZeroAlgebraicClosureCondition_6
  projectiveVarieties_32 : SmoothHypersurfacesBGtSummandData → (∀ a, 0 < a → ProjectiveVarietiesCondition_4 a 0) → AddSubmonoidEtaleCoordinates → ProjectiveVarieties.MvPolynomialIsHomogeneousCondition_6 → ProjectiveVarietiesCondition_18 → ∀ a, 0 < a → CharZeroMvPolynomialCondition_13 a 0
  hLtInProof_8 : SmoothHypersurfacesBGtSummandData → CharZeroValuationSubringCondition_4 → ProjectiveVarietiesCondition_16 → ∀ a b, 0 < a → 0 < b → CharZeroMvPolynomialCondition_13 a b
  hMap_167 : SmoothHypersurfacesBGtSummandData → CharZeroMvPolynomialCondition_22 → CharZeroAdjoinCondition_3 → MvPolynomialCharZeroCondition_3 → CharZeroAlgebraicClosureCondition_6 → CharZeroIntermediateFieldCondition_27
  hMap_178 : SmoothHypersurfacesBGtSummandData → CharZeroAevalCondition_2
  hMap_202 : SmoothHypersurfacesBGtSummandData → ValuationSubringMatrixCondition_4
  hMap_181 : SmoothHypersurfacesBGtSummandData → ValuationSubringMatrixCondition_4 → CharZeroIsAlgClosureCondition_6
  hMap_166 : SmoothHypersurfacesBGtSummandData → CharZeroAevalCondition_2 → CharZeroIsAlgClosureCondition_6 → CharZeroIsAlgClosureCondition_5
  linear : SmoothHypersurfacesBGtSummandData → CharZeroIdealCondition_6 → CharZeroIntermediateFieldCondition_27 → CharZeroIsAlgClosureCondition_5 → ∀ a b, 0 < a → CharZeroMvPolynomialCondition_13 a b → SummandCompactnessTheory.CharZeroIntermediateFieldCondition_2 a b

structure ComponentsSummandData : Prop where
  hMap_218 : IdealIdentitySummandData → CharZeroValuationSubringCondition_11 → CharZeroAlgebraicIndependent_6
  aevalEqValuationSubring : IdealIdentitySummandData → MvPolynomialMatrixInlCondition → MvPolynomialMvPolynomialCondition_5
  hMap_248 : IdealIdentitySummandData → ValuationSubringIdealCondition_3 → SubmoduleSpanCondition_23 → CharZeroIdealCondition_7
  hMap_176 : IdealIdentitySummandData → MvPolynomialAlgebraicClosure_2
  hMap_241 : IdealIdentitySummandData → CharZeroAlgebraicClosureCondition_2 → ProjectiveVarietiesCondition_16 → CharZeroMvPolynomialCondition_22 → CharZeroAdjoinCondition_3 → MvPolynomialMvPolynomialCondition_5 → CharZeroIdealCondition_7 → MvPolynomialAlgebraicClosure_2 → CharZeroIntermediateFieldCondition_28
  components : IdealIdentitySummandData → ModelIsAdmissibleCondition
  hMap_238 : IdealIdentitySummandData → IsPrimeIsHomogeneousCondition → BirationalCaseIsFunctionField
  hMap_243 : IdealIdentitySummandData → IsPrimeIsHomogeneousCondition → IsCompactDomainCondition → DerivationBirationalCaseCondition
  hMap_196 : IdealIdentitySummandData → CharZeroValuationSubringCondition_22
  hMap_210 : IdealIdentitySummandData → ValuationSubringValuationCondition_5
  hMap_174 : IdealIdentitySummandData → BirationalCaseIsFunctionField → DerivationBirationalCaseCondition → CharZeroValuationSubringCondition_22 → ValuationSubringValuationCondition_5 → CharZeroIsAlgClosureCondition_3
  projectiveVarieties_2 : IdealIdentitySummandData → CharZeroIntermediateFieldCondition_28 → ModelIsAdmissibleCondition → CharZeroIsAlgClosureCondition_3 → SummandCompactnessTheory.CharZeroIntermediateFieldCondition

theorem addGt_16 (o : SmoothHypersurfacesBGtSummandData) (q : SummandContentProperSummandData) (summandInProof_6 : CharZeroNumberFieldCondition) (summandInProof_5 : CharZeroIntermediateFieldCondition_18) :
    ∀ a b, 0 < a → CharZeroMvPolynomialCondition_13 a b → SummandCompactnessTheory.CharZeroIntermediateFieldCondition_2 a b :=
  have hSummand_16 := q.hMap_159 o summandInProof_6 summandInProof_5
  have hSummand_19 := q.hMap_219 o
  have hSummand := q.hMap_206 o
  have hSummand_21 := q.hMap_240 o hSummand
  have hSummandIdentity_4 := q.summand o
  have hContentIdentity_2 := q.content o hSummandIdentity_4
  have hProperIdentity := q.proper o
  have hSummand_20 := q.hMap_220 o hProperIdentity
  have hSummand_6 := q.hMap_245 o
  have hSummand_7 := q.hMap_233 o hSummandIdentity_4
  have hSummand_11 := q.hMap_201 o hContentIdentity_2 hProperIdentity hSummand_6
  have hSummand_2 := q.hMap_242 o hSummandIdentity_4 hSummand_20 hSummand_6 hSummand_7 hSummand_11
  have hInrIdentityIdentity_2 := q.inrIdentity o hSummand_19
  have hSummand_4 := q.hMap_207 o
  have hSummand_24 := q.hMap_167 o hSummand_16 hSummand_21 hInrIdentityIdentity_2 hSummand_4
  have hSummand_18 := q.hMap_178 o
  have hSummand_17 := q.hMap_202 o
  have hSummand_14 := q.hMap_181 o hSummand_17
  have hSummand_12 := q.hMap_166 o hSummand_18 hSummand_14
  have hLinearIdentity := q.linear o hSummand_2 hSummand_24 hSummand_12
  hLinearIdentity

theorem summandContent (o : SmoothHypersurfacesBGtSummandData) (o' : IdealIdentitySummandData) (q : SummandContentProperSummandData) (q' : ComponentsSummandData) (summandInProof_6 : CharZeroNumberFieldCondition) (summandInProof_5 : CharZeroIntermediateFieldCondition_18)
    (effectiveInProof_15 : CharZeroAlgebraicClosureCondition_2) (summandInProof_7 : ProjectiveVarietiesCondition_16) : SummandCompactnessTheory.CharZeroIntermediateFieldCondition :=
  have hSummand_16 := q.hMap_159 o summandInProof_6 summandInProof_5
  have hSummand_19 := q.hMap_219 o
  have hSummand := q.hMap_206 o
  have hSummand_21 := q.hMap_240 o hSummand
  have hSummandIdentity_4 := q.summand o
  have hContentIdentity_2 := q.content o hSummandIdentity_4
  have hProperIdentity := q.proper o
  have hSummand_20 := q.hMap_220 o hProperIdentity
  have hSummand_15 := q'.aevalEqValuationSubring o' hSummand_19
  have hSummand_13 := q'.hMap_248 o' hSummandIdentity_4 hSummand_20
  have hSummand_22 := q'.hMap_176 o'
  have hSummand_3 := q'.hMap_241 o' effectiveInProof_15 summandInProof_7 hSummand_16 hSummand_21 hSummand_15 hSummand_13 hSummand_22
  have hComponentsIdentity := q'.components o'
  have hSummand_10 := q'.hMap_238 o' hContentIdentity_2
  have hSummand_23 := q'.hMap_243 o' hContentIdentity_2 hProperIdentity
  have hSummand_9 := q'.hMap_196 o'
  have hSummand_8 := q'.hMap_210 o'
  have hSummand_5 := q'.hMap_174 o' hSummand_10 hSummand_23 hSummand_9 hSummand_8
  have dualInProof_83 := q'.projectiveVarieties_2 o' hSummand_3 hComponentsIdentity hSummand_5
  dualInProof_83

end ProjectiveVarieties.D
