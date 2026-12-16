import P.ShafarevichVarieties.NonIsotrivialFamilies.EuclideanSpaceDerivation
import P.ShafarevichVarieties.SmallHeightTwists.Szpiro

namespace SmoothHypersurfaces

structure SmoothHypersurfacesSubmoduleChart : Prop where
  smoothHypersurfaces_2 : ValuationSubringCondition_3
  smoothHypersurfaces_6 : CharZeroValuationSubringCondition_9
  flowInProof : CharZeroMvPolynomialCondition_9
  submoduleChart : CharZeroIntermediateFieldCondition_16
  globalInProof_8 : SubalgebraIsFractionRingCondition_2

structure TangentTangentSmoothHypersurfaces : Prop where
  globalInProof_3 : SmoothHypersurfacesCondition
  flowInProof_4 : MvPolynomialIsHomogeneousCondition_3
  hMap_86 : MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4
  smoothHypersurfaces : CharZeroIsAlgebraicCondition
  intermediateFieldAlgebraicNumbers : DerivationIntermediateFieldCondition
  transversalImpl : MvPolynomialIsHomogeneousCondition_3 → CharZeroMvPolynomialCondition_16
  lift : Lift
  smoothHypersurfacesLift : MvPolynomialIsHomogeneousCondition_3 → CharZeroMvPolynomialCondition_16 → Lift → CharZeroIsAlgClosedCondition_22
  globalInProof_6 : MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_3
  base : MvPolynomialIsHomogeneousCondition_3 → CharZeroIsAlgebraicCondition → CharZeroIsAlgClosedCondition_22 → ValuationSubringMvPolynomial_3 → Base
  desc : CharZeroIsAlgebraicCondition → CharZeroValuationSubringCondition_3
  smoothHypersurfaces_8 : CharZeroValuationSubringCondition_3 → CharZeroAlgebraicClosureCondition_3
  flow : PairSpaceCondition
  smoothHypersurfaces_10 : NormedAddCommGroupInnerProduct_6
  positive : MvPolynomialIsHomogeneousCondition_3 → NormedAddCommGroupInnerProduct_6 → MvPolynomialIsHomogeneousCondition_10
  hMap_90 : MvPolynomialIsHomogeneousCondition_3 → FiniteTypeDerivationCondition_2
  smoothHypersurfaces_16 : NormedAddCommGroupInnerProduct_6 → FiniteTypeDerivationCondition
  logIdentity_21 : MvPolynomialIsHomogeneousCondition_3 → PairSpaceCondition → ValuationStrictCondition
  hformHchart : SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → NormedAddCommGroupInnerProduct_6 → ValuationStrictCondition → NumberFieldMvPolynomialCondition_5
  hMap_190 : SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → MvPolynomialIsHomogeneousCondition_26
  core : ProjectiveVarietiesCondition_4 → SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4 → CharZeroIsAlgebraicCondition → DerivationIntermediateFieldCondition → MvPolynomialIsHomogeneousCondition_10 → FiniteTypeDerivationCondition_2 → FiniteTypeDerivationCondition →
    NumberFieldMvPolynomialCondition_5 → MvPolynomialIsHomogeneousCondition_26 → CharZeroIntermediateFieldCondition_16 → SubalgebraIsFractionRingCondition_2 → Core
  smoothHypersurfacesCore : SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4 → CharZeroIsAlgebraicCondition → Core → AlgebraicIndependentDerivation
  subInProof_61 : SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4 → CharZeroIsAlgClosedCondition_22 → ValuationSubringMvPolynomial_3 → ValuationSubringCondition_3 → CharZeroValuationSubringCondition_5
  smoothHypersurfacesExplicitBounds : MvPolynomialIsHomogeneousCondition_3 → CharZeroIsAlgebraicCondition → ValuationSubringMvPolynomial_3 → Base → CharZeroAlgebraicClosureCondition_3 → CharZeroValuationSubringCondition_9 → AlgebraicIndependentDerivation → CharZeroValuationSubringCondition_5 → MvPolynomialIsHomogeneousCondition_6
  cardBound : UnivFilterCondition
  smoothHypersurfaces_5 : CharZeroValuationSubringCondition
  smoothHypersurfaces_3 : NumberFieldExpCondition
  sizeRootImpl : PolynomialMvPolynomialCondition_8
  specialiseImpl : MvPolynomialIsHomogeneousCondition_3 → UnivFilterCondition → NumberFieldExpCondition → PolynomialMvPolynomialCondition_8 → CharZeroAlgebraicClosureCondition
  hMap_110 : SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4 → MvPolynomialIsHomogeneousCondition_6 → CharZeroMvPolynomialCondition_9 → NumberFieldExpCondition → CharZeroAlgebraicClosureCondition → CharZeroIntermediateFieldCondition_30
  aMemIntermediateField : CharZeroIntermediateFieldCondition_30 → MatrixMvPolynomialMatrixZeroLocus
  resHuHcard : SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → CharZeroValuationSubringCondition → NumberFieldMvPolynomialCondition_11
  hMap_144 : MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_5
  hMap_135 : MvPolynomialIsHomogeneousCondition_3 → AddSubmonoidIsHomogeneousCondition_4
  reduced : MatrixIsSymmHermiteHermiteData
  traceDual : CharZeroValuationSubringCondition → NumberFieldIsIntegralCondition
  flowInProof_3 : NumberFieldTraceCondition
  dualBasis : MatrixIsSymmHermiteHermiteData → NumberFieldDimCondition
  algebraicIndependentGtIdeal : CharZeroValuationSubringCondition → NumberFieldDimCondition → NumberFieldIsIntegralCondition → NumberFieldTraceCondition → PrimeCharPCondition
  smoothHypersurfaces_9 : NumberFieldFinrankCondition_60
  glue : MaxCandidateOrderCondition
  flowInProof_2 : NumberFieldHeightOneSpectrum_3
  trueGt : MvPolynomialIsHomogeneousCondition_3 → CharZeroValuationSubringCondition → NumberFieldExpCondition → NumberFieldMvPolynomialCondition_11 → ValuationSubringMvPolynomial_5 → AddSubmonoidIsHomogeneousCondition_4 → PrimeCharPCondition → NumberFieldFinrankCondition_60 → MatrixMvPolynomialMatrixZeroLocus → NumberFieldFinrankCondition_6
  szpiroCountSzpiroConjectureSharp : MvPolynomialIsHomogeneousCondition_3 → CharZeroValuationSubringCondition → NumberFieldExpCondition → NumberFieldFinrankCondition_6 → ComputableNumberFieldCondition_2
  szpiroCountSzpiroConjectureSharp_2 : MvPolynomialIsHomogeneousCondition_3 → CharZeroValuationSubringCondition → NumberFieldMvPolynomialCondition_11 → ValuationSubringMvPolynomial_5 → AddSubmonoidIsHomogeneousCondition_4 → MatrixIsSymmHermiteHermiteData → NumberFieldFinrankCondition_6 → ComputableMvPolynomialCondition
  finiteness : MvPolynomialIsHomogeneousCondition_3 → CharZeroValuationSubringCondition → NumberFieldMvPolynomialCondition_11 → ValuationSubringMvPolynomial_5 → NumberFieldHeightOneSpectrum_3 → NumberFieldFinrankCondition_6 → MatrixHcritCondition
  szpiroConjectureSharpOverField : SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4 → CharZeroValuationSubringCondition → NumberFieldExpCondition → MaxCandidateOrderCondition → NumberFieldFinrankCondition_6 → SzpiroImpl
  smoothHypersurfacesQuantitative : SzpiroImpl → NumberFieldHeightOneSpectrum_2

theorem matrixRadicalArrGt (hm : ProjectiveVarietiesCondition_4) (l : TangentTangentSmoothHypersurfaces) (x : SmoothHypersurfacesSubmoduleChart) : MvPolynomialIsHomogeneousCondition_6 :=
  have constantCoeffEqAdd := l.flowInProof_4
  have gi := l.hMap_86 constantCoeffEqAdd
  have starIdentity_2 := l.smoothHypersurfacesLift constantCoeffEqAdd (l.transversalImpl constantCoeffEqAdd) l.lift
  have sl := l.globalInProof_6 constantCoeffEqAdd
  have co := l.core hm l.globalInProof_3 constantCoeffEqAdd gi l.smoothHypersurfaces l.intermediateFieldAlgebraicNumbers (l.positive constantCoeffEqAdd l.smoothHypersurfaces_10) (l.hMap_90 constantCoeffEqAdd)
    (l.smoothHypersurfaces_16 l.smoothHypersurfaces_10) (l.hformHchart l.globalInProof_3 constantCoeffEqAdd l.smoothHypersurfaces_10 (l.logIdentity_21 constantCoeffEqAdd l.flow))
    (l.hMap_190 l.globalInProof_3 constantCoeffEqAdd) x.submoduleChart x.globalInProof_8
  l.smoothHypersurfacesExplicitBounds constantCoeffEqAdd l.smoothHypersurfaces sl (l.base constantCoeffEqAdd l.smoothHypersurfaces starIdentity_2 sl) (l.smoothHypersurfaces_8 (l.desc l.smoothHypersurfaces)) x.smoothHypersurfaces_6
    (l.smoothHypersurfacesCore l.globalInProof_3 constantCoeffEqAdd gi l.smoothHypersurfaces co) (l.subInProof_61 l.globalInProof_3 constantCoeffEqAdd gi starIdentity_2 sl x.smoothHypersurfaces_2)

theorem hyperbolicGtAck (hm : ProjectiveVarietiesCondition_4) (l : TangentTangentSmoothHypersurfaces) (x : SmoothHypersurfacesSubmoduleChart) :
    MatrixHcritCondition ∧ ComputableNumberFieldCondition_2 ∧ ComputableMvPolynomialCondition ∧ SzpiroImpl ∧ NumberFieldHeightOneSpectrum_2 :=
  have constantCoeffEqAdd := l.flowInProof_4
  have gi := l.hMap_86 constantCoeffEqAdd
  have ge := l.aMemIntermediateField (l.hMap_110 l.globalInProof_3 constantCoeffEqAdd gi (matrixRadicalArrGt hm l x) x.flowInProof l.smoothHypersurfaces_3
    (l.specialiseImpl constantCoeffEqAdd l.cardBound l.smoothHypersurfaces_3 l.sizeRootImpl))
  have ta := l.resHuHcard l.globalInProof_3 constantCoeffEqAdd l.smoothHypersurfaces_5
  have measureInProof_2 := l.trueGt constantCoeffEqAdd l.smoothHypersurfaces_5 l.smoothHypersurfaces_3 ta (l.hMap_144 constantCoeffEqAdd) (l.hMap_135 constantCoeffEqAdd)
    (l.algebraicIndependentGtIdeal l.smoothHypersurfaces_5 (l.dualBasis l.reduced) (l.traceDual l.smoothHypersurfaces_5) l.flowInProof_3) l.smoothHypersurfaces_9 ge
  have sz := l.szpiroConjectureSharpOverField l.globalInProof_3 constantCoeffEqAdd gi l.smoothHypersurfaces_5 l.smoothHypersurfaces_3 l.glue measureInProof_2
  ⟨l.finiteness constantCoeffEqAdd l.smoothHypersurfaces_5 ta (l.hMap_144 constantCoeffEqAdd) l.flowInProof_2 measureInProof_2, l.szpiroCountSzpiroConjectureSharp constantCoeffEqAdd l.smoothHypersurfaces_5 l.smoothHypersurfaces_3 measureInProof_2,
    l.szpiroCountSzpiroConjectureSharp_2 constantCoeffEqAdd l.smoothHypersurfaces_5 ta (l.hMap_144 constantCoeffEqAdd) (l.hMap_135 constantCoeffEqAdd) l.reduced measureInProof_2, sz, l.smoothHypersurfacesQuantitative sz⟩

end SmoothHypersurfaces
