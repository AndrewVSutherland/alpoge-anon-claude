import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.Irred
import P.ShafarevichVarieties.ComputableSearch.NumberFieldFinrankCondition

namespace ProjectiveVarieties

structure CramerGeneratesSolutionsGlobalData : Prop extends InrGtFlowData where
  cramer : MatrixMvPolynomialCondition_2
  matrixNeZero : ExpSymSubmoduleValuationSubringData
  adjoinEqTop_2 : GeneratesInProof
  globalInProof_5 : IsHomogeneousGenCondition_3
  solutions : IsDomainIsHomogeneousCondition
  reg : CoeffEvalCondition
  globalInProof_3 : SmoothHypersurfacesCondition
  globalInProof_4 : EtaleCoordinatesSourceCondition_2
  globalInProof_12 : ValuationSubringAevalCondition_3
  globalInProof_9 : IsDomainCharZeroCondition
  globalInProof : CharZeroAevalCondition
  tangent : TangentImpl
  globalInProof_6 : ValuationSubringMvPolynomial_3
  base : Base
  subInProof_61 : CharZeroValuationSubringCondition_5
  globalInProof_16 : FiniteTypeDerivationCondition_3
  coeffInProof_10 : IsOpenAnalyticOnNhdCondition_2
  normLePow_2 : AddSubmonoidEuclideanSpaceCondition_2
  specialiseImpl : CharZeroAlgebraicClosureCondition
  existsIdealIsPrime : NumberFieldCharZeroCondition_7
  globalInProof_10 : MatrixValCondition_2
  globalInProof_11 : IsDomainIsLocalRingCondition
  globalInProof_15 : IsDomainIsLocalRingCondition_2
  derive : IntermediateFieldAdjoinCondition_3
  ratio : IdealInrBoundCondition_2
  globalInProof_14 : ValuationSubringIdealCondition_6
  closure : ValuationSubringIdealCondition_2
  globalInProof_2 : ValuationSubringSubgroupCondition
  globalInProof_7 : ValuationSubringPerfectField
  stabInProof_7 : CharZeroValuationSubringCondition_16
  stabInProof_4 : CharZeroIdealCondition_3
  globalInProof_13 : NumberFieldFinrankCondition_108
  powDvdIdeal : lamInProof
  hGGIndep : AddSubmonoidCoeffCondition
  global : NumberFieldFinrankCondition_13
  globalInProof_8 : SubalgebraIsFractionRingCondition_2
  smoothHypersurfaces : SmoothHypersurfaces.CharZeroIsAlgebraicCondition
  intermediateFieldAlgebraicNumbers : SmoothHypersurfaces.DerivationIntermediateFieldCondition
  flow : SmoothHypersurfaces.PairSpaceCondition
  smoothHypersurfaces_10 : SmoothHypersurfaces.NormedAddCommGroupInnerProduct_6
  smoothHypersurfaces_2 : SmoothHypersurfaces.ValuationSubringCondition_3
  smoothHypersurfaces_6 : SmoothHypersurfaces.CharZeroValuationSubringCondition_9
  submoduleChart : SmoothHypersurfaces.CharZeroIntermediateFieldCondition_16
  cardBound : SmoothHypersurfaces.UnivFilterCondition
  smoothHypersurfaces_5 : SmoothHypersurfaces.CharZeroValuationSubringCondition
  smoothHypersurfaces_3 : SmoothHypersurfaces.NumberFieldExpCondition
  sizeRootImpl : SmoothHypersurfaces.PolynomialMvPolynomialCondition_8
  dualBasis : SmoothHypersurfaces.NumberFieldDimCondition
  algebraicIndependentGtIdeal : SmoothHypersurfaces.PrimeCharPCondition
  smoothHypersurfaces_9 : SmoothHypersurfaces.NumberFieldFinrankCondition_60

structure UniformBoundsValuationIffUniformData : Prop where
  vEqZero : UniformBounds.MatrixIsHomogeneousCondition
  valuationIff : UniformBounds.RelativeInequalityAtValuation
  uniformBounds : UniformBounds.UpdateSubringCondition
  uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition
  rel : UniformBounds.MvPolynomialCardCondition
  factorialBound : UniformBounds.NumberFieldFinrankCondition_2
  evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition
  pow : UniformBounds.NumberFieldSubfieldCondition
  coeffMembership : UniformBounds.OverRelativeInequalityAtCondition
  valuationInProof_5 : UniformBounds.ColIdentityCardCondition
  colIdentity : UniformBounds.submoduleInProof_70

structure RingsPatchesGlobalData : Prop where
  rings : CramerGeneratesSolutionsGlobalData → CharZeroDerivationCondition
  hMap_40 : CramerGeneratesSolutionsGlobalData → CharZeroIsDomainCondition
  qMemAlgebraMap : CramerGeneratesSolutionsGlobalData → IsDomainIsNoetherianRingCondition
  hMap_38 : CramerGeneratesSolutionsGlobalData → IsHomogeneousFilterCondition
  hMap_76 : CramerGeneratesSolutionsGlobalData → CharZeroTrdegCondition_3
  evalEqZero_6 : CramerGeneratesSolutionsGlobalData → CardFilterCardCondition
  aevalIdentityWittVector : CramerGeneratesSolutionsGlobalData → DerivationIsHomogeneousCondition
  hMap_18 : CramerGeneratesSolutionsGlobalData → IsLocalRingIsHomogeneousCondition
  patches : CramerGeneratesSolutionsGlobalData → CharZeroIsDomainCondition → CharZeroTrdegCondition_3 → DerivationIsHomogeneousCondition → IsLocalRingIsHomogeneousCondition → CharZeroIntermediateFieldCondition_19 → ProjectiveVarietiesCondition_31
  hMap_251 : CramerGeneratesSolutionsGlobalData → CardFilterCardCondition → ProjectiveVarietiesCondition_37
  hMap_184 : CramerGeneratesSolutionsGlobalData → CardFilterCardCondition → ProjectiveVarietiesCondition_29
  hMap_170 : CramerGeneratesSolutionsGlobalData → CardFilterCardCondition → ProjectiveVarietiesCondition_26
  maximalIdealEqLog : CramerGeneratesSolutionsGlobalData → primeAlgebraicNumbers
  pairwiseEqInjOn : CramerGeneratesSolutionsGlobalData → MeasurableSetAnalyticAtCondition
  null : CramerGeneratesSolutionsGlobalData → CompletionCondition
  hMap_121 : CramerGeneratesSolutionsGlobalData → primeAlgebraicNumbers → SubalgebraIsFractionRingCondition_6
  hMap_58 : CramerGeneratesSolutionsGlobalData → MeasurableSetAnalyticAtCondition → CompletionCondition → SubalgebraIsFractionRingCondition_6 → SubalgebraIsFractionRingCondition_4
  hMap_186 : CramerGeneratesSolutionsGlobalData → CardFilterCardCondition → SubalgebraIsFractionRingCondition_4 → ProjectiveVarietiesCondition_38
  irred : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → IrredImpl
  injectiveMvPolynomial : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → IsLocalRingIsHomogeneousCondition → ValuationMvPolynomialCondition_2
  hMap_187 : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → InrBoundGenCondition
  effectiveInProof_8 : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → DerivationIsHomogeneousCondition → IsLocalRingIsHomogeneousCondition → GenValuationSubringCondition
  projectiveVarieties_4 : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → IntegralClosureCondition
  projectiveVarieties_5 : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → IntegralClosureCondition → DerivationIsIntegralCondition
  differentiableAtGtTop : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → IsDomainIsNoetherianRingCondition → IntegralClosureCondition → DerivationIsIntegralCondition → OpensDifferentiableAtToMulData
  integral : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → DerivationIsHomogeneousCondition → IsLocalRingIsHomogeneousCondition → OpensDifferentiableAtToMulData → Integral
  integralInProof_31 : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → CharZeroIsDomainCondition → IsHomogeneousFilterCondition → Integral → GenUniformBoundsCondition
  normLePadicAlgCl : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → DerivationIsHomogeneousCondition → GenValuationSubringCondition → GenUniformBoundsCondition → CoeffFrameCondition
  toAddEquivInProof : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → ValuationFilterCondition_2
  hMap_225 : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → UniformBoundsIsPointCondition
  mvPolynomialInProof_395 : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → CoeffFrameCondition → ValuationFilterCondition_2 → UniformBoundsIsPointCondition → IsPointUniformBoundsCondition
  polynomialIdentityFactorial : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → IsAlgebraicIntermediateField
  product : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → IsAlgebraicIntermediateField → UniformBoundsAlgebraicNumbers
  root : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → SubmonoidMatrixSubmoduleIdealData
  mvPolynomialInProof_4 : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → IrredImpl → ValuationMvPolynomialCondition_2 → InrBoundGenCondition → GenValuationSubringCondition → Integral → IsPointUniformBoundsCondition → UniformBoundsAlgebraicNumbers → SubmonoidMatrixSubmoduleIdealData → ComputableFactorialCondition
  hMap_50 : CramerGeneratesSolutionsGlobalData → FieldRangeSubfieldCondition
  hMap_31 : CramerGeneratesSolutionsGlobalData → ProjectiveVarietiesCondition_12 → FderivMvPolynomialCondition
  hMap_92 : CramerGeneratesSolutionsGlobalData → ProjectiveVarietiesCondition_12
  logInProof_28 : CramerGeneratesSolutionsGlobalData → ArithmeticAbelianHeightsCondition_5
  hMap_193 : CramerGeneratesSolutionsGlobalData → FieldRangeSubfieldCondition → FderivMvPolynomialCondition → ArithmeticAbelianHeightsCondition_5 → ProjectiveVarietiesCondition_20
  hMap_70 : CramerGeneratesSolutionsGlobalData → ArithmeticAbelianHeightsCondition_5 → SubalgebraDerivationCondition_2
  connected : CramerGeneratesSolutionsGlobalData → MvPolynomialIsPreconnectedCondition
  bounded : CramerGeneratesSolutionsGlobalData → FieldRangeSubfieldCondition → FderivMvPolynomialCondition → ArithmeticAbelianHeightsCondition_5 → MvPolynomialIsPreconnectedCondition → MvPolynomialEvalCondition_21 → BoundedDegreeImpl
  isLocallyConstantInProof_2 : CramerGeneratesSolutionsGlobalData → FieldRangeSubfieldCondition → ProjectiveVarietiesCondition_12 → ContinuousAtCondition → ProjectiveVarietiesCondition_25
  line : CramerGeneratesSolutionsGlobalData → FieldRangeSubfieldCondition → FderivMvPolynomialCondition → ProjectiveVarietiesCondition_12 → ArithmeticAbelianHeightsCondition_5 → ContinuousAtCondition → IsAlgClosedCharZeroCondition
  derivationCondition_9 : CramerGeneratesSolutionsGlobalData → ArithmeticAbelianHeightsCondition_5 → DerivationCondition_10
  matrixCondition_26 : CramerGeneratesSolutionsGlobalData → FieldRangeSubfieldCondition → FderivMvPolynomialCondition → ArithmeticAbelianHeightsCondition_5 → MatrixCondition_18
  birationalInProof_38 : CramerGeneratesSolutionsGlobalData → ProjectiveVarietiesCondition_20 → SpacePtsConditionCondition_3
  derivationCondition_5 : CramerGeneratesSolutionsGlobalData → DerivationCondition_8
  boundedDegree_78 : CramerGeneratesSolutionsGlobalData → ArithmeticUnivCondition → ComputableFactorialCondition → CharZeroDerivationCondition → ProjectiveVarietiesCondition_31 → ProjectiveVarietiesCondition_37 → ProjectiveVarietiesCondition_29 → ProjectiveVarietiesCondition_26 → ProjectiveVarietiesCondition_38 → FderivMvPolynomialCondition → ProjectiveVarietiesCondition_20 → BoundedDegreeImpl → AlgebraicNumbersSubalgebraCondition
  derivationCondition_8 : CramerGeneratesSolutionsGlobalData → CharZeroDerivationCondition → ArithmeticAbelianHeightsCondition_5 → ProjectiveVarietiesCondition_25 → IsAlgClosedCharZeroCondition → DerivationCondition_10 → DerivationCondition_8 → MatrixConditionCondition_7
  polynomialMvPolynomial_8 : CramerGeneratesSolutionsGlobalData → IsAlgClosedDerivationCondition
  derivationCondition_3 : CramerGeneratesSolutionsGlobalData → IsAlgClosedDerivationCondition → DerivationCondition_8 → MatrixConditionCondition_7 → IsAlgClosedMatrixConditionCondition
  matrixAevalSubalgebra : CramerGeneratesSolutionsGlobalData → CharZeroIntermediateFieldCondition_4 → AlgebraicNumbersSubalgebraCondition → SubalgebraDerivationCondition_2 → MatrixCondition_18 → SpacePtsConditionCondition_3 → IsAlgClosedMatrixConditionCondition → ValuationSubringOverCondition_9
  hMap_161 : CramerGeneratesSolutionsGlobalData → ValuationSubringOverCondition_9 → CharZeroIsAlgClosedCondition_53
  hMap_71 : CramerGeneratesSolutionsGlobalData → CharZeroAlgebraicClosureCondition_5
  hMap_217 : CramerGeneratesSolutionsGlobalData → CharZeroIsAlgClosedCondition_53 → CharZeroAlgebraicClosureCondition_5 → CharZeroValuationSubringCondition_4
  projectiveVarieties_14 : CramerGeneratesSolutionsGlobalData → CharZeroValuationSubringCondition_4 → CharZeroIdealCondition_5
  germCoeff : CramerGeneratesSolutionsGlobalData → primeAlgebraicNumbers → DerivationSubalgebraCondition
  present : CramerGeneratesSolutionsGlobalData → CharZeroIntermediateFieldCondition_15
  hMap_211 : CramerGeneratesSolutionsGlobalData → CharZeroValuationSubringCondition_4 → MvPolynomialAevalCondition_24 → NumberFieldFinrankCondition_135
  hMap_169 : CramerGeneratesSolutionsGlobalData → ValuationSubringCondition_9
  preImp : CramerGeneratesSolutionsGlobalData → ValuationSubringIdealCondition_4
  hMap_226 : CramerGeneratesSolutionsGlobalData → NumberFieldFinrankCondition_124
  polynomialMvPolynomial_2 : CramerGeneratesSolutionsGlobalData → ValuationSubringCondition_9 → ValuationSubringIdealCondition_4 → NumberFieldFinrankCondition_124 → NumberFieldFinrankCondition_16
  hMap_252 : CramerGeneratesSolutionsGlobalData → NumberFieldFinrankCondition_119
  hMap_185 : CramerGeneratesSolutionsGlobalData → NumberFieldFinrankCondition_119 → NumberFieldFinrankCondition_164
  hMap_208 : CramerGeneratesSolutionsGlobalData → NumberFieldValuationSubringCondition_6
  reduce : CramerGeneratesSolutionsGlobalData → NumberFieldFinrankCondition_16 → NumberFieldFinrankCondition_164 → NumberFieldValuationSubringCondition_6 → NumberFieldFinrankCondition_12
  rationalPoint_5 : CramerGeneratesSolutionsGlobalData → NumberFieldFinrankCondition_135 → NumberFieldFinrankCondition_12 → ∀ a b, 0 < a → 0 < b → NumberFieldFinrankCondition_6 a b

theorem starIdentityLift (f : SmoothHypersurfaces.TangentTangentSmoothHypersurfaces) (x : SmoothHypersurfaces.SmoothHypersurfacesSubmoduleChart) (decreasingByInProof : SmoothHypersurfaces.Hodge.ContinuousOnMetricCondition) (equivPerm : SubalgebraIsFractionRingCondition_2) (l : SmoothHypersurfacesCramerRadicalData) (m : TangentTangentSmoothHypersurfaces)
    (t : DeriveConstantRatioFlowData) : CramerGeneratesSolutionsGlobalData :=
  have k := matrixRadical f l m
  have isNonarchimedeanFactorial := k.toSmoothHypersurfacesSatGenFlowData
  have gg := m.globalInProof_9 k
  have existsCastSubmatrix := m.globalInProof k (m.globalInProof_12 k) gg
  have starIdentity_2 := m.smoothHypersurfacesLift k.aevalInProof f.lift
  have sl := m.globalInProof_6 k.aevalInProof
  have mm := t.globalInProof_11 isNonarchimedeanFactorial
  have cl := t.closure k.field
  have fl := t.globalInProof_2 k mm cl
  have aevalMemSubmodule := t.ratio isNonarchimedeanFactorial t.globalInProof_10 (t.constant isNonarchimedeanFactorial)
  have sf := t.globalInProof_7 k (t.sep isNonarchimedeanFactorial t.globalInProof_10 mm aevalMemSubmodule
    (t.hMap_95 isNonarchimedeanFactorial t.globalInProof_10 t.derive (t.isSchemeTheoreticallyDominantSpec isNonarchimedeanFactorial) (t.globalInProof_14 t.globalInProof_10))) cl fl
  have st := t.adjoinLeSubmodule k fl sf (t.zMod_57 k.aevalInProof) (t.submoduleLeSum k.aevalInProof) (t.lieEqIsNilpotent k.aevalInProof)
  have ta := t.powDvdIdeal k f.smoothHypersurfaces_5 gg (t.globalInProof_15 isNonarchimedeanFactorial) m.existsIdealIsPrime
  have sz := t.hGGIndep k.aevalInProof f.smoothHypersurfaces_5
  ⟨k, l.cramer, l.matrixNeZero, l.adjoinEqTop_2 k.sat k.gen k.field l.cramer l.matrixNeZero, l.globalInProof_5 k.gen l.cramer, l.solutions k.gen,
    l.reg k.gen (l.free k.gen) (l.existsSubmonoidIsLocalization k.gen) l.flowInProof_5, m.globalInProof_3 k, m.globalInProof_4 k, m.globalInProof_12 k, gg, existsCastSubmatrix,
    m.tangent k (m.globalInProof_4 k), sl, m.base k f.smoothHypersurfaces starIdentity_2 sl, m.subInProof_61 k (m.globalInProof_3 k) (m.globalInProof_12 k) starIdentity_2 sl x.smoothHypersurfaces_2,
    m.globalInProof_16 f.flow, m.coeffInProof_10 k, m.normLePow_2 decreasingByInProof, m.specialiseImpl k.aevalInProof f.cardBound f.smoothHypersurfaces_3 f.sizeRootImpl, m.existsIdealIsPrime, t.globalInProof_10,
    mm, t.globalInProof_15 isNonarchimedeanFactorial, t.derive, aevalMemSubmodule, t.globalInProof_14 t.globalInProof_10, cl, fl, sf, t.stabInProof_7 k st (t.hMap_54 k (m.globalInProof_4 k)),
    t.stabInProof_4 k st, t.globalInProof_13 k.aevalInProof f.smoothHypersurfaces f.sizeRootImpl m.existsIdealIsPrime, ta, sz,
    t.global k f.smoothHypersurfaces_5 f.smoothHypersurfaces_3 f.glue existsCastSubmatrix fl sf ta sz, equivPerm, f.smoothHypersurfaces, f.intermediateFieldAlgebraicNumbers, f.flow, f.smoothHypersurfaces_10, x.smoothHypersurfaces_2,
    x.smoothHypersurfaces_6, x.submoduleChart, f.cardBound, f.smoothHypersurfaces_5, f.smoothHypersurfaces_3, f.sizeRootImpl, f.dualBasis f.reduced,
    f.algebraicIndependentGtIdeal f.smoothHypersurfaces_5 (f.dualBasis f.reduced) (f.traceDual f.smoothHypersurfaces_5) f.flowInProof_3, f.smoothHypersurfaces_9⟩

theorem ringsPatches (o : CramerGeneratesSolutionsGlobalData) (u : UniformBoundsValuationIffUniformData) (q : RingsPatchesGlobalData) (hHV : ArithmeticUnivCondition) (globalInProof_21 : CharZeroIntermediateFieldCondition_19) (globalInProof_20 : MvPolynomialEvalCondition_21)
    (globalInProof_17 : ContinuousAtCondition) (globalInProof_18 : CharZeroIntermediateFieldCondition_4) : CharZeroValuationSubringCondition_4 ∧ CharZeroIdealCondition_5 :=
  have hRingsIdentity := q.rings o
  have hGlobal_12 := q.hMap_40 o
  have hGlobal_4 := q.qMemAlgebraMap o
  have hGlobal_14 := q.hMap_38 o
  have hGlobal_10 := q.hMap_76 o
  have placeInProof_32 := q.evalEqZero_6 o
  have hGlobal_19 := q.aevalIdentityWittVector o
  have residueInProof_2 := q.hMap_18 o
  have hPatchesIdentity := q.patches o hGlobal_12 hGlobal_10 hGlobal_19 residueInProof_2 globalInProof_21
  have hGlobal_27 := q.hMap_251 o placeInProof_32
  have hGlobal_34 := q.hMap_184 o placeInProof_32
  have hGlobal_18 := q.hMap_170 o placeInProof_32
  have hGlobal := q.maximalIdealEqLog o
  have argumentInProof_15 := q.pairwiseEqInjOn o
  have reflInProof_12 := q.null o
  have hGlobal_9 := q.hMap_121 o hGlobal
  have hGlobal_7 := q.hMap_58 o argumentInProof_15 reflInProof_12 hGlobal_9
  have hGlobal_25 := q.hMap_186 o placeInProof_32 hGlobal_7
  have irredInProof_7 := q.irred o u
  have hGlobal_28 := q.injectiveMvPolynomial o u residueInProof_2
  have hGlobal_31 := q.hMap_187 o u
  have hEffectiveIdentity_12 := q.effectiveInProof_8 o u hGlobal_19 residueInProof_2
  have hProjectiveVarietiesIdentity := q.projectiveVarieties_4 o u
  have hProjectiveVarietiesIdentity_2 := q.projectiveVarieties_5 o u hProjectiveVarietiesIdentity
  have reflInProof_11 := q.differentiableAtGtTop o u hGlobal_4 hProjectiveVarietiesIdentity hProjectiveVarietiesIdentity_2
  have hTypeInProof_14 := q.integral o u hGlobal_19 residueInProof_2 reflInProof_11
  have hIntegralIdentity_5 := q.integralInProof_31 o u hGlobal_12 hGlobal_14 hTypeInProof_14
  have hGlobal_26 := q.normLePadicAlgCl o u hGlobal_19 hEffectiveIdentity_12 hIntegralIdentity_5
  have hGlobal_3 := q.toAddEquivInProof o u
  have hGlobal_22 := q.hMap_225 o u
  have hMvPolynomialIdentity_98 := q.mvPolynomialInProof_395 o u hGlobal_26 hGlobal_3 hGlobal_22
  have hGlobal_6 := q.polynomialIdentityFactorial o u
  have hProductIdentity_2 := q.product o u hGlobal_6
  have hRoot := q.root o u
  have matrixCondition_92 := q.mvPolynomialInProof_4 o u irredInProof_7 hGlobal_28 hGlobal_31 hEffectiveIdentity_12 hTypeInProof_14 hMvPolynomialIdentity_98 hProductIdentity_2 hRoot
  have hGlobal_11 := q.hMap_50 o
  have hGlobal_2 := q.hMap_31 o (q.hMap_92 o)
  have hGlobal_5 := q.hMap_92 o
  have hLogIdentity_153 := q.logInProof_28 o
  have hGlobal_21 := q.hMap_193 o hGlobal_11 hGlobal_2 hLogIdentity_153
  have hGlobal_15 := q.hMap_70 o hLogIdentity_153
  have hConnectedIdentity := q.connected o
  have hclosedInProof_11 := q.bounded o hGlobal_11 hGlobal_2 hLogIdentity_153 hConnectedIdentity globalInProof_20
  have hGlobal_16 := q.isLocallyConstantInProof_2 o hGlobal_11 hGlobal_5 globalInProof_17
  have isWeightedHomogeneous_33 := q.line o hGlobal_11 hGlobal_2 hGlobal_5 hLogIdentity_153 globalInProof_17
  have hDerivationConditionIdentity := q.derivationCondition_9 o hLogIdentity_153
  have hMatrixConditionIdentity_11 := q.matrixCondition_26 o hGlobal_11 hGlobal_2 hLogIdentity_153
  have hBirationalIdentity := q.birationalInProof_38 o hGlobal_21
  have hDerivationConditionIdentity_4 := q.derivationCondition_5 o
  have hBoundedDegreeIdentity_29 := q.boundedDegree_78 o hHV matrixCondition_92 hRingsIdentity hPatchesIdentity hGlobal_27 hGlobal_34 hGlobal_18 hGlobal_25 hGlobal_2 hGlobal_21 hclosedInProof_11
  have hDerivationConditionIdentity_2 := q.derivationCondition_8 o hRingsIdentity hLogIdentity_153 hGlobal_16 isWeightedHomogeneous_33 hDerivationConditionIdentity hDerivationConditionIdentity_4
  have hGlobal_13 := q.polynomialMvPolynomial_8 o
  have hDerivationConditionIdentity_3 := q.derivationCondition_3 o hGlobal_13 hDerivationConditionIdentity_4 hDerivationConditionIdentity_2
  have hGlobal_33 := q.matrixAevalSubalgebra o globalInProof_18 hBoundedDegreeIdentity_29 hGlobal_15 hMatrixConditionIdentity_11 hBirationalIdentity hDerivationConditionIdentity_3
  have hGlobal_32 := q.hMap_161 o hGlobal_33
  have hGlobal_8 := q.hMap_71 o
  have globalInProof_19 := q.hMap_217 o hGlobal_32 hGlobal_8
  have hProjectiveVarietiesIdentity_3 := q.projectiveVarieties_14 o globalInProof_19
  ⟨globalInProof_19, hProjectiveVarietiesIdentity_3⟩

theorem reduceInProof_2 (o : CramerGeneratesSolutionsGlobalData) (q : RingsPatchesGlobalData) (t : DeriveConstantRatioFlowData) (globalInProof_19 : CharZeroValuationSubringCondition_4) (globalInProof_22 : MvPolynomialAevalCondition_24) : ProjectiveVarietiesCondition_9 :=
  have hGlobal_20 := q.hMap_211 o globalInProof_19 globalInProof_22
  have searchInProof_17 := q.hMap_169 o
  have searchInProof_18 := q.preImp o
  have hGlobal_30 := q.hMap_226 o
  have hGlobal_23 := q.polynomialMvPolynomial_2 o searchInProof_17 searchInProof_18 hGlobal_30
  have hGlobal_17 := q.hMap_252 o
  have hGlobal_24 := q.hMap_185 o hGlobal_17
  have hGlobal_29 := q.hMap_208 o
  have interInProof_5 := q.reduce o hGlobal_23 hGlobal_24 hGlobal_29
  have hRationalPointIdentity_6 := q.rationalPoint_5 o hGlobal_20 interInProof_5
  fun a b ha hb =>
    have h := t.szpiroConjectureSharpOverField o.toInrGtFlowData o.smoothHypersurfaces_3 o.globalInProof o.stabInProof_4 o.global a b ha (hRationalPointIdentity_6 a b ha hb)
    ⟨t.smoothHypersurfacesQuantitative a b h, h⟩

end ProjectiveVarieties
