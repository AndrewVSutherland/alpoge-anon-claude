module
public import P.SzpiroConjecture.SzpiroFromAbc.Corollaries
public import P.SzpiroConjecture.SzpiroFromAbc.ComputablePrimrec
public import P.SzpiroConjecture.SzpiroFromAbc.CastNonnegDivLeOne
public import P.SzpiroConjecture.SzpiroFromAbc.AddIdentityLinearCombination
public import P.SzpiroConjecture.SzpiroFromAbc.EqZeroOrPosDivisorsZero
public import P.SzpiroConjecture.SzpiroFromAbc.LogHcond
public import P.SzpiroConjecture.SzpiroFromAbc.CastNonnegMax
public import P.SzpiroConjecture.SzpiroFromAbc.SzpiroIndexCastNonneg
public import P.SzpiroConjecture.SzpiroFromAbc.SzpiroIndex
public import P.SzpiroConjecture.SzpiroFromAbc.SzpiroIndexMax
public import P.SzpiroConjecture.SzpiroFromAbc.SzpiroIndexCastNonneg2
public import P.SzpiroConjecture.SzpiroFromAbc.ComputableCondition
public import P.SzpiroConjecture.SzpiroFromAbc.ComputableSzpiroIndex
public import P.SzpiroConjecture.SzpiroFromAbc.AddBoundMulLeMulOfNonnegLeft
public import P.SzpiroConjecture.SzpiroFromAbc.AddIdentityMax
public import P.SzpiroConjecture.SzpiroFromAbc.MulSumHconst
public import P.SzpiroConjecture.SzpiroFromAbc.DivLeOneCastNonneg
public import P.SzpiroConjecture.SzpiroFromAbc.KeyNumberField
public import P.SzpiroConjecture.SzpiroFromAbc.KeyNumberField2
public import P.SzpiroConjecture.SzpiroFromAbc.LeTransCastAbs
public import P.SzpiroConjecture.SzpiroFromAbc.NatAbsNatAbsNeZero

@[expose] public section

namespace Corollaries

theorem corollariesInProof_274 : NaturalInequalityAtCondition_11 := corollariesInProof_336 szpiroIndexCastNonneg_2

theorem corollariesInProof_93 : NaturalInequalityAtCondition_9 :=
  corollariesInProof_332 divLeOneCastNonneg_2

theorem corollariesInProof_226 : NaturalInequalityAtCondition_3 :=
  corollariesInProof_227 szpiroIndexMax

theorem corollariesInProof_251 : NaturalInequalityAtCondition_7 :=
  corollariesInProof_197 szpiroIndexMax leTransCastAbs

theorem corollariesInProof_194 : NaturalInequalityAtCondition_12 :=
  corollariesInProof_295 szpiroIndexMax leTransCastAbs

theorem corollariesInProof_309 : NaturalInequalityAtCondition_6 :=
  corollariesInProof_219 castNonnegMax

theorem hcontContinuous_3 : NaturalInequalityAtCondition_4 := hcontContinuous_6 addIdentityMax

theorem corollariesInProof_216 : NaturalInequalityAtCondition_10 :=
  corollariesInProof_229 eqZeroOrPosDivisorsZero_2 szpiroIndexMax
    natAbsNatAbsNeZero_4

theorem corollariesInProof_214 : RelativeInequalityAtCondition_6 :=
  corollariesInProof_337 keyNumberField_4

theorem corollariesInProof_156 : SharpInequalityAtSzpiroFieldSharp :=
  corollariesInProof_192 keyNumberField_2

theorem szpiroIndexInProof_3 : RelativeInequalityAtCondition_5 :=
  logExpHComp szpiroIndexInProof_4

theorem corollariesInProof_151 : SharpInequalityAtGeneralisedSzpiro :=
  logExpHComp_2 szpiroIndexCastNonneg

theorem corollariesInProof_184 : RelativeInequalityAtCondition_7 :=
  corollariesInProof_262 keyNumberField_4 mulSumHconst

theorem corollariesLogHcond : NaturalInequalityAtCondition_19 :=
  corollariesInProof_329 addIdentityLinearCombination_2 logHcond
    castNonnegDivLeOne_2

end Corollaries
