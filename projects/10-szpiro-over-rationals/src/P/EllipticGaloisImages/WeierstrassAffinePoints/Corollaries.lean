module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.Corollaries3
public import P.EllipticGaloisImages.WeierstrassAffinePoints.AbsNormAsIdeal
public import P.EllipticGaloisImages.WeierstrassAffinePoints.SubmoduleZModHP
public import P.EllipticGaloisImages.WeierstrassPFunction.HderivHP
public import P.EllipticGaloisImages.WeierstrassPFunction.LatticePeriodPair
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HsurjAddMonoidHom
public import P.EllipticGaloisImages.WeierstrassAffinePoints.H1AddCircle
public import P.EllipticGaloisImages.WeierstrassAffinePoints.IsAlgClosedExistsPowNatEq
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HLMaxPos
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HcardHprod
public import P.EllipticGaloisImages.WeierstrassAffinePoints.CastNeZeroNeZero
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HeightOneSpectrumLog
public import P.EllipticGaloisImages.WeierstrassAffinePoints.MeromorphicOrderAtWeierstrassP
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HevenLattice
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HcardAddSubgroup
public import P.EllipticGaloisImages.WeierstrassAffinePoints.MeromorphicOnUniv
public import P.EllipticGaloisImages.WeierstrassAffinePoints.FixingSubgroupAffine
public import P.EllipticGaloisImages.WeierstrassAffinePoints.RangeMembershipMapAdd
public import P.EllipticGaloisImages.WeierstrassAffinePoints.LatticeConditionMulAdd
public import P.EllipticGaloisImages.WeierstrassPFunction.LatticeDivTwoNotMemLattice
public import P.EllipticGaloisImages.WeierstrassAffinePoints.LogDiscrFinrank
public import P.EllipticGaloisImages.WeierstrassPFunction.LatticeToAddSubgroup
public import P.EllipticGaloisImages.WeierstrassAffinePoints.MaxXRep
public import P.EllipticGaloisImages.WeierstrassAffinePoints.IntermediateFieldAdjoin
public import P.EllipticGaloisImages.WeierstrassPFunction.WeierstrassPSubNeZero
public import P.EllipticGaloisImages.WeierstrassPFunction.AffineEquationIffNonsingularOf
public import P.EllipticGaloisImages.WeierstrassAffinePoints.Corollaries2
public import P.EllipticGaloisImages.WeierstrassAffinePoints.PeriodPairMemLattice
public import P.EllipticGaloisImages.WeierstrassAffinePoints.PeriodPairPeriodPair
public import P.EllipticGaloisImages.WeierstrassAffinePoints.OfIdAlgebraicClosure
public import P.EllipticGaloisImages.WeierstrassAffinePoints.DepGtToAffine
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HinnerLeOrGt
public import P.EllipticGaloisImages.WeierstrassAffinePoints.UnfoldMaxIdentity
public import P.EllipticGaloisImages.WeierstrassAffinePoints.SqrtPosTransLe
public import P.EllipticGaloisImages.WeierstrassAffinePoints.PosSqrtPos
public import P.EllipticGaloisImages.WeierstrassAffinePoints.PosSqrtLeOne
public import P.EllipticGaloisImages.WeierstrassAffinePoints.EqOrNeFinitePlace
public import P.EllipticGaloisImages.WeierstrassPFunction.LatticeZeroMem
public import P.EllipticGaloisImages.WeierstrassAffinePoints.CastNeZeroNeZero2
public import P.EllipticGaloisImages.WeierstrassAffinePoints.IdealExistsMaximalIdealLiesOverOf
public import P.EllipticGaloisImages.WeierstrassAffinePoints.NumberFieldOfModuleFinite
public import P.EllipticGaloisImages.WeierstrassAffinePoints.ToAlgebraAlgebraicClosure
public import P.EllipticGaloisImages.WeierstrassAffinePoints.LogHeightOneSpectru
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HsurjLattice
public import P.EllipticGaloisImages.WeierstrassAffinePoints.TwoCubicBaseChange
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HTToAffine
public import P.EllipticGaloisImages.WeierstrassAffinePoints.FIdentityHclosed
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HmultHstab
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HprodIco
public import P.EllipticGaloisImages.WeierstrassAffinePoints.LogBound
public import P.EllipticGaloisImages.WeierstrassAffinePoints.ExpLog
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HbasisHdich
public import P.EllipticGaloisImages.WeierstrassAffinePoints.AlgebraicIndepOnAlgebraic
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HdescHbasis
public import P.EllipticGaloisImages.WeierstrassAffinePoints.BaseChangeToAffine
public import P.EllipticGaloisImages.WeierstrassAffinePoints.HEvenHsinj
public import P.EllipticGaloisImages.WeierstrassAffinePoints.ExistsPrimeOrderOfDvdCardOut
public import P.EllipticGaloisImages.WeierstrassAffinePoints.AddEquivOfBijective
public import P.EllipticGaloisImages.WeierstrassPFunction.DifferentiableOnDerivWeierstrass

@[expose] public section

namespace Corollaries

theorem corollariesInProof_86 : AbsoluteValueWeierstrassCurve :=
  hinnerLeOrGt (posSqrtPos submoduleZModHP)
    (unfoldMaxIdentity_2 submoduleZModHP) (depGtToAffine submoduleZModHP)

theorem corollariesInProof_371 : AbsoluteValueWeierstrassCurve_3 :=
  posSqrtLeOne corollariesInProof_86 (sqrtPosTransLe h1AddCircle)

theorem maxXRepHprodIco : NumberFieldWeierstrassCurveCondition_43 :=
  fIdentityHclosed absNormAsIdeal maxXRep
    (isAlgClosedExistsPowNatEq (hprodIco addEquivOfBijective)
      corollariesInProof_371 maxXRep)

theorem corollariesInProof_110 : NumberFieldWeierstrassCurveCondition_6 :=
  ofIdAlgebraicClosure twoCubicBaseChange maxXRepHprodIco

theorem hderivHP : CorollariesCondition_328 := fun hf =>
  have ha := latticePeriodPair hf differentiableOnDerivWeierstrass latticeZeroMem
  hsurjAddMonoidHom hf (affineEquationIffNonsingularOf hf (latticeDivTwoNotMemLattice hf))
    (weierstrassPSubNeZero ha (hderivHP_2 differentiableOnDerivWeierstrass ha))

theorem hevenLattice : CorollariesCondition_294 := fun hf =>
  have hh := latticeDivTwoNotMemLattice hf
  have ho := meromorphicOrderAtWeierstrassP hh differentiableOnDerivWeierstrass
  hevenLattice_3 latticeToAddSubgroup
    (hEvenHsinj meromorphicOnUniv ho latticeZeroMem latticeToAddSubgroup)
    (latticeConditionMulAdd hf hh differentiableOnDerivWeierstrass latticeZeroMem
      meromorphicOnUniv ho)

theorem hevenLatticeHsurjLattice_2 (hu : WeierstrassCurvePeriodPairCondition) (hf : PeriodPairLatticeCondition)
    (hs : WeierstrassCurvePeriodPairCondition_3) : NumberFieldWeierstrassCurveCondition_45 :=
  have hg := hderivHP hf
  have hn := hevenLattice hf
  have hb := hLMaxPos hu (hsurjLattice hg hn periodPairMemLattice)
    corollariesInProof_75 hs
  have hc := hcardHprod hb
    (castNeZeroNeZero_2 hu hg hn periodPairPeriodPair)
  have ht := hdescHbasis twoCubicBaseChange
    (baseChangeToAffine_4 algebraicIndepOnAlgebraic) hcardAddSubgroup hc
  hbasisHdich_2 rangeMembershipMapAdd intermediateFieldAdjoin_19 ht
    existsPrimeOrderOfDvdCardOut
    (corollariesInProof_264 (hmultHstab twoCubicBaseChange hTToAffine)
      maxXRepHprodIco (toAlgebraAlgebraicClosure twoCubicBaseChange hb)
      (logHeightOneSpectru eqOrNeFinitePlace))
    (corollariesInProof_248
      (numberFieldOfModuleFinite twoCubicBaseChange idealExistsMaximalIdealLiesOverOf fixingSubgroupAffine
        corollariesInProof_110 ht)
      (castNeZeroNeZero_6 eqOrNeFinitePlace))

theorem uniformCondition_9 (hu : WeierstrassCurvePeriodPairCondition) (hf : PeriodPairLatticeCondition) (hs : WeierstrassCurvePeriodPairCondition_3)
    (hj : UniformCondition_3) : UniformCondition_6 := fun h =>
  logDiscrFinrank (hevenLatticeHsurjLattice_2 hu hf hs) heightOneSpectrumLog_3 (hj h)

theorem expLogLogBound : CorollariesCondition_104 :=
  expLog_7 logBound_208

theorem corollariesInProof_319 (hu : WeierstrassCurvePeriodPairCondition) (hf : PeriodPairLatticeCondition)
    (hs : WeierstrassCurvePeriodPairCondition_3) (hz : QualitativeNaturalAbcCondition) : QualitativeNaturalAbcCondition_9 := fun h =>
  expLogLogBound (hevenLatticeHsurjLattice_2 hu hf hs) (hz h)

end Corollaries
