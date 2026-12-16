module
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition
public import P.SzpiroConjecture.MinimalDiscriminants.Corollaries3
public import P.SzpiroConjecture.MinimalDiscriminants.HComp2
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition2
public import P.SzpiroConjecture.SzpiroFromAbc.IsCoprimeIsCoprimeIffCoprime

@[expose] public section

namespace Corollaries

open AbcStatement

private theorem naturalInequalityAt_2 :
    ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K → WeierstrassCurveIsGloballyMinimal_4 ε K :=
  fun ε K hε hε' hK h ↦ onePosFindGreatest ε K hε hε' hK cRelationKey
    (subNeZeroOneLeIffNeZero ε K hε hε' hK (gcdGcdPosOfNeZeroLeft ε K h))

private theorem logExp_10 : NumberFieldWeierstrassCurveCondition_15 :=
  corollariesInProof_247 hWMinDiscOrd isModelAtDivAt jInvHxdef
    heightOneSpectrumLog_2 jInvFinrank logExp_5

private theorem hCompInProof_6 : NumberFieldWeierstrassCurveCondition_22 :=
  hCompInProof_5 closedBallIndicator notLtLeAntisymm finrankFinrankPos_20

theorem corollariesInProof_336 (h : CorollariesCondition_94) : NaturalInequalityAtCondition_11 :=
  h gcdGcdPosOfNeZeroLeft subNeZeroMax

theorem corollariesInProof_332 (h : CorollariesCondition_55) : NaturalInequalityAtCondition_9 :=
  h gcdGcdPosOfNeZeroLeft subNeZeroOneLeIffNeZero

theorem corollariesInProof_227 (h : CorollariesCondition_88) : NaturalInequalityAtCondition_3 :=
  h gcdGcdPosOfNeZeroLeft subNeZeroOneLeIffNeZero cRelationKey onePosFindGreatest

theorem corollariesInProof_197 (leMaxRight : CorollariesCondition_88) (h : CorollariesCondition_76) :
    NaturalInequalityAtCondition_7 :=
  (h (corollariesInProof_227 leMaxRight)).1

theorem corollariesInProof_295 (leMaxRight : CorollariesCondition_88) (h : CorollariesCondition_76) :
    NaturalInequalityAtCondition_12 :=
  (h (corollariesInProof_227 leMaxRight)).2

theorem corollariesInProof_219 (h : CorollariesCondition_96) : NaturalInequalityAtCondition_6 :=
  h corollariesInProof_113

theorem hcontContinuous_6 (h : NaturalInequalityAtCondition_8) : NaturalInequalityAtCondition_4 :=
  h (corollariesInProof_265 hcontContinuous maxMaxPos)
    (corollariesInProof_266 weierstrassPExceptAnalyticAt maxLeMaxOfLeLeft) naturalInequalityAt_2

theorem corollariesInProof_229 (hDiv : DivisorsCardCondition_6) (leMaxRight : CorollariesCondition_88)
    (h : CorollariesCondition_89) : NaturalInequalityAtCondition_10 :=
  h hDiv (corollariesInProof_227 leMaxRight)

theorem corollariesInProof_337 (h : CorollariesCondition_54) : RelativeInequalityAtCondition_6 :=
  h logIdentityLog (isModelAtDivAt hWMinDiscOrd) jInvHxdef
    heightOneSpectrumLog_2

theorem corollariesInProof_192 (h : CorollariesCondition_52) :
    SharpInequalityAtSzpiroFieldSharp :=
  h logTameCondDivNonneg (isModelAtDivAt hWMinDiscOrd) jInvHxdef
    heightOneSpectrumLog_2

theorem logExpHComp (h : CorollariesCondition_95) : RelativeInequalityAtCondition_5 :=
  h logExp_10 hCompInProof_6

theorem logExpHComp_2 (h : CorollariesCondition_81) :
    SharpInequalityAtGeneralisedSzpiro :=
  h logExp_10 hCompInProof_6

theorem corollariesInProof_262 (argumentInProof_81 : CorollariesCondition_54)
    (h : SzpiroIndexCondition) : RelativeInequalityAtCondition_7 :=
  fun A hA ↦ h A (corollariesInProof_337 argumentInProof_81 A hA).2

theorem corollariesInProof_329 (argumentInProof_15 : WeierstrassCurveCurveAreaCondition_2) (argumentInProof_14 : CorollariesCondition_135)
    (h : CorollariesCondition_217) : NaturalInequalityAtCondition_19 :=
  h (argumentInProof_14 isCoprimeIsCoprimeIffCoprime_2 corollariesInProof_317 argumentInProof_15)

end Corollaries
