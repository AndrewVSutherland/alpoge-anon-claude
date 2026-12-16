module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.Corollaries
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.EncardLeEncardGt
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.FiniteOfEncardLeCoe
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.PrimrecToComp
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.HLMaxPos
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.RootsBiUnion
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.TsumLeOfSumLePair
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.UnfoldFinrank
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.FinrankHsplit
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.TsumNonneg
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.CastNeZeroNeZero
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.ToAlgebraAlgebraicClosure
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.LogBoundGcongr
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.HunitBaseChange
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.BaseChangeMap2
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.LogBoundFinrank
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.CondExpMinDiscOrd
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.HbasisHdich
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.BaseChangeMap
public import P.EllipticGaloisImages.NonSurjectiveHeightBounds.NatAbsNeZero

@[expose] public section

namespace Corollaries.WeierstrassCurveBaseChangeTheory

open AbcStatement

theorem hcardHprod_2 (hu : WeierstrassCurvePeriodPairCondition) (hf : PeriodPairLatticeCondition) (hs : WeierstrassCurvePeriodPairCondition_3) :
    FInProof_2 :=
  have hg := hderivHP hf
  have hn := hevenLattice hf
  hdescHbasis twoCubicBaseChange
    (baseChangeToAffine_4 algebraicIndepOnAlgebraic) hcardAddSubgroup
    (hcardHprod
      (hLMaxPos hu (hsurjLattice hg hn periodPairMemLattice)
        corollariesInProof_75 hs)
      (castNeZeroNeZero_2 hu hg hn periodPairPeriodPair))

theorem hcardHprodHbasisHdich (hu : WeierstrassCurvePeriodPairCondition) (hf : PeriodPairLatticeCondition)
    (hs : WeierstrassCurvePeriodPairCondition_3) : CorollariesCondition_38 :=
  have ht := hcardHprod_2 hu hf hs
  have hb := hLMaxPos_2 hu
    (hsurjLattice (hderivHP hf) (hevenLattice hf)
      periodPairMemLattice)
    (tsumNonneg tsumLeOfSumLePair) hs
  hbasisHdich rangeMembershipMapAdd intermediateFieldAdjoin_19 ht
    existsPrimeOrderOfDvdCardOut _
    (corollariesInProof_339
      (hmultHstab twoCubicBaseChange hTToAffine) maxXRepHprodIco
      (toAlgebraAlgebraicClosure_2 twoCubicBaseChange _ hb)
      (logBoundGcongr eqOrNeFinitePlace))
    (corollariesInProof_233
      (numberFieldOfModuleFinite twoCubicBaseChange idealExistsMaximalIdealLiesOverOf fixingSubgroupAffine
        corollariesInProof_110 ht)
      (castNeZeroNeZero_7 eqOrNeFinitePlace))

theorem ackGt_41 (hr : CorollariesCondition_38) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d, NumberFieldFinrankCondition_155 d (1 / 3600) (A d 3599)) :
    NumberFieldWeierstrassCurveCondition_67 (corollariesInProof_60 A) ∧ SmoothModelIsProperCondition (ackGt_4 A) ∧
      NumberFieldHeightOneSpectrum_42 (ackGt_12 A) ∧
      NumberFieldHeightOneSpectrum_33 (ackGt_33 A) :=
  have hb := finrankHsplit hr heightOneSpectrumLog_3 A hA
  have hh := logBoundFinrank A hb
  have he := arithmeticGenusGt (unfoldFinrank_2 eqOrNeFinitePlace) hh
  ⟨hb, hh, he, encardLeEncardGt rootsBiUnion he⟩

theorem ackGt_26 (hu : WeierstrassCurvePeriodPairCondition) (hf : PeriodPairLatticeCondition) (hs : WeierstrassCurvePeriodPairCondition_3)
    (hz : RelativeInequalityAtCondition) (hl : NumberFieldHeightOneSpectrum_5) (hp : NumberFieldWeierstrassCurveCondition_9) (hj : NumberFieldWeierstrassCurveCondition_10) :
    AckGtCondition := fun A hA =>
  ackGt_41 (hcardHprodHbasisHdich hu hf hs) A
    (corollariesInProof_205 hz hl hp hj hA)

theorem corollariesInProof_231 (h : AckGtCondition) : CorollariesCondition_261 :=
  fun A hA =>
    have hs := baseChangeMap_3
      (hunitBaseChange condExpMinDiscOrd) _ (h A hA).1
    ⟨hs, natAbsNeZero_2 _ hs⟩

theorem ackGt_38 (hu : WeierstrassCurvePeriodPairCondition) (hf : PeriodPairLatticeCondition)
    (hs : WeierstrassCurvePeriodPairCondition_3) (hz : RelativeInequalityAtCondition) (hl : NumberFieldHeightOneSpectrum_5) (hp : NumberFieldWeierstrassCurveCondition_9)
    (hj : NumberFieldWeierstrassCurveCondition_10) : CorollariesCondition_261 :=
  corollariesInProof_231 (ackGt_26 hu hf hs hz hl hp hj)

theorem logBound_399 (hu : WeierstrassCurvePeriodPairCondition) (hf : PeriodPairLatticeCondition)
    (hs : WeierstrassCurvePeriodPairCondition_3) (hi : NaturalInequalityAtCondition_2) (hh : CorollariesCondition_15) (hm : WeierstrassCurveIsGloballyMinimal_2)
    (hg : CorollariesCondition_19) : CorollariesCondition_269 := fun K hK =>
  baseChangeMap_2 logBound_208 (hcardHprodHbasisHdich hu hf hs) (K 82)
    (oneBound_175 hK 82) (oneBound_182 hi hh hm hg hK)

end Corollaries.WeierstrassCurveBaseChangeTheory
