import P.ShafarevichVarieties.FlatIntegralModels.PerfectFieldVal
import P.ShafarevichVarieties.HypersurfaceFiniteness.TangentTangentSmoothHypersurfaces

namespace ProjectiveVarieties

structure SmoothHypersurfacesCramerRadicalData : Prop where
  flowInProof_10 : IdealInrBoundCondition
  flowInProof_6 : SubringGenCondition
  flowInProof_9 : IdealAlgebraMapCondition
  smoothHypersurfaces_46 : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3 → IdealMoveCondition
  smoothHypersurfaces_4 : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3 → IdealInrBoundCondition → IdealMoveCondition → IdealMoveCondition_2
  smoothHypersurfaces_20 : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3 → SubringGenCondition → IdealMoveCondition → GenMoveCondition
  cramer : MatrixMvPolynomialCondition_2
  matrixNeZero : ExpSymSubmoduleValuationSubringData
  hMap_47 : ExpSymSubmoduleValuationSubringData → EvalIdealCondition
  radical : IdealInrBoundCondition → SubringGenCondition → IdealAlgebraMapCondition → EvalIdealCondition → IsAlgClosedSubringCondition
  adjoinEqTop_2 : IdealInrBoundCondition → SubringGenCondition → IdealAlgebraMapCondition → MatrixMvPolynomialCondition_2 → ExpSymSubmoduleValuationSubringData → GeneratesInProof
  globalInProof_5 : SubringGenCondition → MatrixMvPolynomialCondition_2 → IsHomogeneousGenCondition_3
  hYEqZero : IdealInrBoundCondition → SubringGenCondition → MvPolynomialCardCondition_17
  solutions : SubringGenCondition → IsDomainIsHomogeneousCondition
  free : SubringGenCondition → LeadInlCarrier
  existsSubmonoidIsLocalization : SubringGenCondition → CharZeroIsHomogeneousCondition
  flowInProof_5 : IdealIsHomogeneousCondition_2
  reg : SubringGenCondition → LeadInlCarrier → CharZeroIsHomogeneousCondition → IdealIsHomogeneousCondition_2 → CoeffEvalCondition
  generatesInProof_2 : SubringGenCondition → IsAlgClosedSubringCondition → GeneratesInProof → MvPolynomialCardCondition_17 → IsDomainIsHomogeneousCondition → CoeffEvalCondition → IsDomainCharZeroCondition_3
  hMap_49 : IdealInrBoundCondition → SubringGenCondition → MatrixMvPolynomialCondition_2 → IsAlgClosedSubringCondition → IsHomogeneousGenCondition_3 → MvPolynomialCardCondition_17 → IsDomainIsHomogeneousCondition → CoeffEvalCondition → IsDomainCharZeroCondition_3 → IsDomainCharZeroCondition_4
  hMap_123 : IdealInrBoundCondition → SubringGenCondition → IdealAlgebraMapCondition → IsAlgClosedSubringCondition → IsDomainIsHomogeneousCondition → CoeffEvalCondition → IsDomainCharZeroCondition_4 → IsDomainCharZeroCondition_7
  smoothHypersurfaces_26 : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3 → IdealInrBoundCondition → SubringGenCondition → IdealAlgebraMapCondition → IdealMoveCondition → IdealMoveCondition_2 → GenMoveCondition → SubmoduleSpanCondition_33
  hMap_13 : IdealInrBoundCondition → SubringGenCondition → MatrixMvPolynomialCondition_2 → IsHomogeneousGenCondition_3 → InjectiveRangeCondition_4
  hMap_149 : SubringGenCondition → GenInjectiveCondition
  hMap_30 : IdealInrBoundCondition → SubringGenCondition → IsDomainIsHomogeneousCondition → CoeffEvalCondition → TopBotCondition_2
  generatesInProof : IdealInrBoundCondition → SubringGenCondition → GeneratesInProof → CharZeroIdealCondition_8
  chartImpl : EtaleCoordinates
  divides : ExpSymSubmoduleValuationSubringData → EtaleCoordinates → IsIntegralCondition_2
  hMap_237 : SubringGenCondition → EvalIdealCondition → IsIntegralCondition_2 → IdealAddSubmonoidCondition → AddSubmonoidConeCondition
  hMap_216 : SubringGenCondition → IsAlgClosedSubringCondition → AddSubmonoidConeCondition → AddSubmonoidIsHomogeneousCondition_7

structure SmoothHypersurfacesSatGenFlowData : Prop where
  subst : SmoothHypersurfaces.MvPolynomialIsHomogeneousCondition_3
  sat : IdealInrBoundCondition
  gen : SubringGenCondition
  field : IdealAlgebraMapCondition
  move : IdealMoveCondition
  smoothHypersurfaces_4 : IdealMoveCondition_2
  smooth : GenMoveCondition
  hMap_47 : EvalIdealCondition
  radical : IsAlgClosedSubringCondition
  hYEqZero : MvPolynomialCardCondition_17
  hMap_123 : IsDomainCharZeroCondition_7
  nice : SubmoduleSpanCondition_33
  hMap_13 : InjectiveRangeCondition_4
  hMap_149 : GenInjectiveCondition
  hMap_30 : TopBotCondition_2
  generatesInProof : CharZeroIdealCondition_8

structure InrGtFlowData : Prop extends SmoothHypersurfacesSatGenFlowData where
  aevalInProof : AevalCondition_4
  valueEqZero_11 : ElimInrCoeffCondition
  inrGt_2 : IsHomogeneousInrGtCondition

structure TangentTangentSmoothHypersurfaces : Prop where
  aevalCondition_5 : AevalCondition_4
  flowInProof_8 : ElimInrCoeffCondition
  flowInProof_7 : IsHomogeneousInrGtCondition
  globalInProof_3 : InrGtFlowData → SmoothHypersurfacesCondition
  globalInProof_4 : InrGtFlowData → EtaleCoordinatesSourceCondition_2
  globalInProof_12 : InrGtFlowData → ValuationSubringAevalCondition_3
  globalInProof_9 : InrGtFlowData → IsDomainCharZeroCondition
  globalInProof : InrGtFlowData → ValuationSubringAevalCondition_3 → IsDomainCharZeroCondition → CharZeroAevalCondition
  tangent : InrGtFlowData → EtaleCoordinatesSourceCondition_2 → TangentImpl
  smoothHypersurfacesLift : AevalCondition_4 → SmoothHypersurfaces.Lift → CharZeroIsAlgClosedCondition_22
  globalInProof_6 : AevalCondition_4 → ValuationSubringMvPolynomial_3
  base : InrGtFlowData → SmoothHypersurfaces.CharZeroIsAlgebraicCondition → CharZeroIsAlgClosedCondition_22 → ValuationSubringMvPolynomial_3 → Base
  subInProof_61 : InrGtFlowData → SmoothHypersurfacesCondition → ValuationSubringAevalCondition_3 → CharZeroIsAlgClosedCondition_22 → ValuationSubringMvPolynomial_3 → SmoothHypersurfaces.ValuationSubringCondition_3 → CharZeroValuationSubringCondition_5
  globalInProof_16 : SmoothHypersurfaces.PairSpaceCondition → FiniteTypeDerivationCondition_3
  coeffInProof_10 : InrGtFlowData → IsOpenAnalyticOnNhdCondition_2
  normLePow_2 : SmoothHypersurfaces.Hodge.ContinuousOnMetricCondition → AddSubmonoidEuclideanSpaceCondition_2
  positive : SmoothHypersurfaces.NormedAddCommGroupInnerProduct_6 → IsOpenAnalyticOnNhdCondition_2 → MvPolynomialIsHomogeneousCondition_10
  hMap_90 : InrGtFlowData → FiniteTypeDerivationCondition_3 → IsOpenAnalyticOnNhdCondition_2 → FiniteTypeDerivationCondition_2
  smoothHypersurfaces_16 : InrGtFlowData → SmoothHypersurfaces.NormedAddCommGroupInnerProduct_6 → FiniteTypeDerivationCondition_3 → IsOpenAnalyticOnNhdCondition_2 → FiniteTypeDerivationCondition
  logIdentity_21 : SmoothHypersurfaces.PairSpaceCondition → IsOpenAnalyticOnNhdCondition_2 → AddSubmonoidEuclideanSpaceCondition_2 → ValuationStrictCondition
  hformHchart : InrGtFlowData → SmoothHypersurfaces.NormedAddCommGroupInnerProduct_6 → ValuationStrictCondition → NumberFieldMvPolynomialCondition_5
  core : InrGtFlowData → SmoothHypersurfacesCondition → SmoothHypersurfaces.CharZeroIsAlgebraicCondition → SmoothHypersurfaces.DerivationIntermediateFieldCondition → MvPolynomialIsHomogeneousCondition_10 → FiniteTypeDerivationCondition_2 → FiniteTypeDerivationCondition → NumberFieldMvPolynomialCondition_5 → SmoothHypersurfaces.CharZeroIntermediateFieldCondition_16 →
    SubalgebraIsFractionRingCondition_2 → Core
  smoothHypersurfacesCore : InrGtFlowData → SmoothHypersurfacesCondition → SmoothHypersurfaces.CharZeroIsAlgebraicCondition → Core → AlgebraicIndependentDerivation
  smoothHypersurfacesExplicitBounds : InrGtFlowData → SmoothHypersurfaces.CharZeroIsAlgebraicCondition → ValuationSubringMvPolynomial_3 → Base → SmoothHypersurfaces.CharZeroAlgebraicClosureCondition_3 → SmoothHypersurfaces.CharZeroValuationSubringCondition_9 → AlgebraicIndependentDerivation → CharZeroValuationSubringCondition_5 → MvPolynomialIsHomogeneousCondition_6
  specialiseImpl : AevalCondition_4 → SmoothHypersurfaces.UnivFilterCondition → SmoothHypersurfaces.NumberFieldExpCondition → SmoothHypersurfaces.PolynomialMvPolynomialCondition_8 → CharZeroAlgebraicClosureCondition
  existsIdealIsPrime : NumberFieldCharZeroCondition_7
  aMemIntermediateField : InrGtFlowData → SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_6 → SmoothHypersurfaces.CharZeroMvPolynomialCondition_9 → SmoothHypersurfaces.NumberFieldExpCondition → CharZeroAlgebraicClosureCondition → NumberFieldCharZeroCondition_7 → MatrixMvPolynomialMatrixZeroLocus
  zMod_22 : InrGtFlowData → CharZeroAevalCondition → IsDomainCharZeroCondition → TangentImpl → FiniteTypeDerivationCondition_3 → IsOpenAnalyticOnNhdCondition_2 → AddSubmonoidIsHomogeneousCondition_7 → AddSubmonoidEtaleCoordinates

structure DeriveConstantRatioFlowData : Prop where
  globalInProof_10 : MatrixValCondition_2
  globalInProof_11 : SmoothHypersurfacesSatGenFlowData → IsDomainIsLocalRingCondition
  globalInProof_15 : SmoothHypersurfacesSatGenFlowData → IsDomainIsLocalRingCondition_2
  derive : IntermediateFieldAdjoinCondition_3
  isSchemeTheoreticallyDominantSpec : SmoothHypersurfacesSatGenFlowData → PerfectFieldIdealCondition
  constant : SmoothHypersurfacesSatGenFlowData → IdealIsHomogeneousCondition
  ratio : SmoothHypersurfacesSatGenFlowData → MatrixValCondition_2 → IdealIsHomogeneousCondition → IdealInrBoundCondition_2
  globalInProof_14 : MatrixValCondition_2 → ValuationSubringIdealCondition_6
  hMap_95 : SmoothHypersurfacesSatGenFlowData → MatrixValCondition_2 → IntermediateFieldAdjoinCondition_3 → PerfectFieldIdealCondition → ValuationSubringIdealCondition_6 → ValuationSubringPerfectField_2
  sep : SmoothHypersurfacesSatGenFlowData → MatrixValCondition_2 → IsDomainIsLocalRingCondition → IdealInrBoundCondition_2 → ValuationSubringPerfectField_2 → SubmoduleLiftCondition
  closure : IdealAlgebraMapCondition → ValuationSubringIdealCondition_2
  globalInProof_2 : InrGtFlowData → IsDomainIsLocalRingCondition → ValuationSubringIdealCondition_2 → ValuationSubringSubgroupCondition
  globalInProof_7 : InrGtFlowData → SubmoduleLiftCondition → ValuationSubringIdealCondition_2 → ValuationSubringSubgroupCondition → ValuationSubringPerfectField
  zMod_57 : AevalCondition_4 → IsAlgClosedMatrixCondition_2
  submoduleLeSum : AevalCondition_4 → IsAlgClosedValuationPrimesCondition
  lieEqIsNilpotent : AevalCondition_4 → IsAlgClosedMatrixCondition
  adjoinLeSubmodule : InrGtFlowData → ValuationSubringSubgroupCondition → ValuationSubringPerfectField → IsAlgClosedMatrixCondition_2 → IsAlgClosedValuationPrimesCondition → IsAlgClosedMatrixCondition → Stab
  hMap_54 : InrGtFlowData → EtaleCoordinatesSourceCondition_2 → CharZeroValuationSubringCondition_14
  stabInProof_7 : InrGtFlowData → Stab → CharZeroValuationSubringCondition_14 → CharZeroValuationSubringCondition_16
  stabInProof_4 : InrGtFlowData → Stab → CharZeroIdealCondition_3
  globalInProof_13 : AevalCondition_4 → SmoothHypersurfaces.CharZeroIsAlgebraicCondition → SmoothHypersurfaces.PolynomialMvPolynomialCondition_8 → NumberFieldCharZeroCondition_7 → NumberFieldFinrankCondition_108
  powDvdIdeal : InrGtFlowData → SmoothHypersurfaces.CharZeroValuationSubringCondition → IsDomainCharZeroCondition → IsDomainIsLocalRingCondition_2 → NumberFieldCharZeroCondition_7 → lamInProof
  hGGIndep : AevalCondition_4 → SmoothHypersurfaces.CharZeroValuationSubringCondition → AddSubmonoidCoeffCondition
  trueGt : InrGtFlowData → SmoothHypersurfaces.CharZeroValuationSubringCondition → SmoothHypersurfaces.NumberFieldExpCondition → SmoothHypersurfaces.PrimeCharPCondition → SmoothHypersurfaces.NumberFieldFinrankCondition_60 → CharZeroAevalCondition → ValuationSubringSubgroupCondition → ValuationSubringPerfectField → CharZeroValuationSubringCondition_16 →
    NumberFieldFinrankCondition_108 → lamInProof → AddSubmonoidCoeffCondition → ∀ a b, 0 < a → NumberFieldFinrankCondition_208 a b → NumberFieldFinrankCondition_6 a b
  global : InrGtFlowData → SmoothHypersurfaces.CharZeroValuationSubringCondition → SmoothHypersurfaces.NumberFieldExpCondition → SmoothHypersurfaces.MaxCandidateOrderCondition → CharZeroAevalCondition → ValuationSubringSubgroupCondition → ValuationSubringPerfectField → lamInProof → AddSubmonoidCoeffCondition → NumberFieldFinrankCondition_13
  szpiroConjectureSharpOverField : InrGtFlowData → SmoothHypersurfaces.NumberFieldExpCondition → CharZeroAevalCondition → CharZeroIdealCondition_3 → NumberFieldFinrankCondition_13 → ∀ a b, 0 < a → NumberFieldFinrankCondition_6 a b → SzpiroImpl a b
  smoothHypersurfacesQuantitative : ∀ a b, SzpiroImpl a b → NumberFieldHeightOneSpectrum_2 a b

theorem matrixRadical_2 (f : SmoothHypersurfaces.TangentTangentSmoothHypersurfaces) (l : SmoothHypersurfacesCramerRadicalData) : SmoothHypersurfacesSatGenFlowData :=
  have constantCoeffEqAdd := f.flowInProof_4
  have mv := l.smoothHypersurfaces_46 constantCoeffEqAdd
  have matrixInProof_8 := l.smoothHypersurfaces_4 constantCoeffEqAdd l.flowInProof_10 mv
  have smImpl := l.smoothHypersurfaces_20 constantCoeffEqAdd l.flowInProof_6 mv
  have lp := l.hMap_47 l.matrixNeZero
  have aevalMemSubmodule := l.radical l.flowInProof_10 l.flowInProof_6 l.flowInProof_9 lp
  have ge := l.adjoinEqTop_2 l.flowInProof_10 l.flowInProof_6 l.flowInProof_9 l.cramer l.matrixNeZero
  have ci := l.globalInProof_5 l.flowInProof_6 l.cramer
  have nz := l.hYEqZero l.flowInProof_10 l.flowInProof_6
  have topIdentity_2 := l.solutions l.flowInProof_6
  have coeffIffRange := l.reg l.flowInProof_6 (l.free l.flowInProof_6) (l.existsSubmonoidIsLocalization l.flowInProof_6) l.flowInProof_5
  have subInProof_11 := l.hMap_49 l.flowInProof_10 l.flowInProof_6 l.cramer aevalMemSubmodule ci nz topIdentity_2 coeffIffRange (l.generatesInProof_2 l.flowInProof_6 aevalMemSubmodule ge nz topIdentity_2 coeffIffRange)
  ⟨constantCoeffEqAdd, l.flowInProof_10, l.flowInProof_6, l.flowInProof_9, mv, matrixInProof_8, smImpl, lp, aevalMemSubmodule, nz,
    l.hMap_123 l.flowInProof_10 l.flowInProof_6 l.flowInProof_9 aevalMemSubmodule topIdentity_2 coeffIffRange subInProof_11,
    l.smoothHypersurfaces_26 constantCoeffEqAdd l.flowInProof_10 l.flowInProof_6 l.flowInProof_9 mv matrixInProof_8 smImpl, l.hMap_13 l.flowInProof_10 l.flowInProof_6 l.cramer ci,
    l.hMap_149 l.flowInProof_6, l.hMap_30 l.flowInProof_10 l.flowInProof_6 topIdentity_2 coeffIffRange, l.generatesInProof l.flowInProof_10 l.flowInProof_6 ge⟩

theorem matrixRadical (f : SmoothHypersurfaces.TangentTangentSmoothHypersurfaces) (l : SmoothHypersurfacesCramerRadicalData) (m : TangentTangentSmoothHypersurfaces) : InrGtFlowData :=
  ⟨matrixRadical_2 f l, m.aevalCondition_5, m.flowInProof_8, m.flowInProof_7⟩

theorem matrixRadicalArrGt (f : SmoothHypersurfaces.TangentTangentSmoothHypersurfaces) (x : SmoothHypersurfaces.SmoothHypersurfacesSubmoduleChart) (decreasingByInProof : SmoothHypersurfaces.Hodge.ContinuousOnMetricCondition) (equivPerm : SubalgebraIsFractionRingCondition_2) (l : SmoothHypersurfacesCramerRadicalData)
    (m : TangentTangentSmoothHypersurfaces) : MvPolynomialIsHomogeneousCondition_6 :=
  have k := matrixRadical f l m
  have el := m.globalInProof_3 k
  have arrGt := m.coeffInProof_10 k
  have starIdentity_2 := m.smoothHypersurfacesLift k.aevalInProof f.lift
  have sl := m.globalInProof_6 k.aevalInProof
  have co := m.core k el f.smoothHypersurfaces f.intermediateFieldAlgebraicNumbers (m.positive f.smoothHypersurfaces_10 arrGt) (m.hMap_90 k (m.globalInProof_16 f.flow) arrGt)
    (m.smoothHypersurfaces_16 k f.smoothHypersurfaces_10 (m.globalInProof_16 f.flow) arrGt) (m.hformHchart k f.smoothHypersurfaces_10 (m.logIdentity_21 f.flow arrGt (m.normLePow_2 decreasingByInProof)))
    x.submoduleChart equivPerm
  m.smoothHypersurfacesExplicitBounds k f.smoothHypersurfaces sl (m.base k f.smoothHypersurfaces starIdentity_2 sl) (f.smoothHypersurfaces_8 (f.desc f.smoothHypersurfaces)) x.smoothHypersurfaces_6
    (m.smoothHypersurfacesCore k el f.smoothHypersurfaces co) (m.subInProof_61 k el (m.globalInProof_12 k) starIdentity_2 sl x.smoothHypersurfaces_2)

theorem matrixRadicalDecreasingBy (f : SmoothHypersurfaces.TangentTangentSmoothHypersurfaces) (x : SmoothHypersurfaces.SmoothHypersurfacesSubmoduleChart) (decreasingByInProof : SmoothHypersurfaces.Hodge.ContinuousOnMetricCondition) (equivPerm : SubalgebraIsFractionRingCondition_2) (l : SmoothHypersurfacesCramerRadicalData)
    (m : TangentTangentSmoothHypersurfaces) : MatrixMvPolynomialMatrixZeroLocus :=
  have k := matrixRadical f l m
  m.aMemIntermediateField k (m.globalInProof_3 k) (matrixRadicalArrGt f x decreasingByInProof equivPerm l m) x.flowInProof f.smoothHypersurfaces_3
    (m.specialiseImpl k.aevalInProof f.cardBound f.smoothHypersurfaces_3 f.sizeRootImpl) m.existsIdealIsPrime

theorem matrixRadicalTangent (f : SmoothHypersurfaces.TangentTangentSmoothHypersurfaces) (toSubmoduleInProof_2 : IdealAddSubmonoidCondition) (l : SmoothHypersurfacesCramerRadicalData) (m : TangentTangentSmoothHypersurfaces) : AddSubmonoidEtaleCoordinates :=
  have k := matrixRadical f l m
  m.zMod_22 k (m.globalInProof k (m.globalInProof_12 k) (m.globalInProof_9 k)) (m.globalInProof_9 k) (m.tangent k (m.globalInProof_4 k)) (m.globalInProof_16 f.flow)
    (m.coeffInProof_10 k) (l.hMap_216 k.gen k.radical (l.hMap_237 k.gen k.hMap_47 (l.divides l.matrixNeZero l.chartImpl) toSubmoduleInProof_2))

theorem toSubmoduleTor {a b : ℕ} (hm : ProjectiveVarietiesCondition_4 a b) (cl : AddSubmonoidEtaleCoordinates) (ge : MatrixMvPolynomialMatrixZeroLocus) : NumberFieldFinrankCondition_208 a b := by
  intro s N n d r
  obtain ⟨c, θ, toSubmoduleInProof_2, tor⟩ := hm N n d (CardZModCondition s N d)
  obtain ⟨𝒞, h⟩ := cl s N n d a b θ tor
  obtain ⟨c', hc⟩ := ge s N n d a b c θ 𝒞 toSubmoduleInProof_2 r
  exact ⟨c', fun K _ _ hr M F h0 hF => hc K hr M F h0 ((h K F).2 hF)⟩

theorem hyperbolicGtAck {a b : ℕ} (ha : 0 < a) (ge : NumberFieldFinrankCondition_208 a b) (f : SmoothHypersurfaces.TangentTangentSmoothHypersurfaces) (l : SmoothHypersurfacesCramerRadicalData) (m : TangentTangentSmoothHypersurfaces) (t : DeriveConstantRatioFlowData) :
    NumberFieldHeightOneSpectrum_2 a b ∧ SzpiroImpl a b :=
  have k := matrixRadical f l m
  have isNonarchimedeanFactorial := k.toSmoothHypersurfacesSatGenFlowData
  have existsCastSubmatrix := m.globalInProof k (m.globalInProof_12 k) (m.globalInProof_9 k)
  have mm := t.globalInProof_11 isNonarchimedeanFactorial
  have cl := t.closure k.field
  have fl := t.globalInProof_2 k mm cl
  have sf := t.globalInProof_7 k (t.sep isNonarchimedeanFactorial t.globalInProof_10 mm (t.ratio isNonarchimedeanFactorial t.globalInProof_10 (t.constant isNonarchimedeanFactorial))
    (t.hMap_95 isNonarchimedeanFactorial t.globalInProof_10 t.derive (t.isSchemeTheoreticallyDominantSpec isNonarchimedeanFactorial) (t.globalInProof_14 t.globalInProof_10))) cl fl
  have st := t.adjoinLeSubmodule k fl sf (t.zMod_57 k.aevalInProof) (t.submoduleLeSum k.aevalInProof) (t.lieEqIsNilpotent k.aevalInProof)
  have ta := t.powDvdIdeal k f.smoothHypersurfaces_5 (m.globalInProof_9 k) (t.globalInProof_15 isNonarchimedeanFactorial) m.existsIdealIsPrime
  have sz := t.hGGIndep k.aevalInProof f.smoothHypersurfaces_5
  have measureInProof_2 := t.trueGt k f.smoothHypersurfaces_5 f.smoothHypersurfaces_3
    (f.algebraicIndependentGtIdeal f.smoothHypersurfaces_5 (f.dualBasis f.reduced) (f.traceDual f.smoothHypersurfaces_5) f.flowInProof_3) f.smoothHypersurfaces_9 existsCastSubmatrix fl sf
    (t.stabInProof_7 k st (t.hMap_54 k (m.globalInProof_4 k))) (t.globalInProof_13 k.aevalInProof f.smoothHypersurfaces f.sizeRootImpl m.existsIdealIsPrime) ta sz a b ha ge
  have h := t.szpiroConjectureSharpOverField k f.smoothHypersurfaces_3 existsCastSubmatrix (t.stabInProof_4 k st) (t.global k f.smoothHypersurfaces_5 f.smoothHypersurfaces_3 f.glue existsCastSubmatrix fl sf ta sz) a b ha measureInProof_2
  ⟨t.smoothHypersurfacesQuantitative a b h, h⟩

theorem szpiro_2 {a b : ℕ} (ha : 0 < a) (hm : ProjectiveVarietiesCondition_4 a b) (f : SmoothHypersurfaces.TangentTangentSmoothHypersurfaces) (x : SmoothHypersurfaces.SmoothHypersurfacesSubmoduleChart) (decreasingByInProof : SmoothHypersurfaces.Hodge.ContinuousOnMetricCondition)
    (equivPerm : SubalgebraIsFractionRingCondition_2) (toSubmoduleInProof_2 : IdealAddSubmonoidCondition) (l : SmoothHypersurfacesCramerRadicalData) (m : TangentTangentSmoothHypersurfaces) (t : DeriveConstantRatioFlowData) :
    NumberFieldHeightOneSpectrum_2 a b ∧ SzpiroImpl a b :=
  hyperbolicGtAck ha (toSubmoduleTor hm (matrixRadicalTangent f toSubmoduleInProof_2 l m) (matrixRadicalDecreasingBy f x decreasingByInProof equivPerm l m)) f l m t

end ProjectiveVarieties
