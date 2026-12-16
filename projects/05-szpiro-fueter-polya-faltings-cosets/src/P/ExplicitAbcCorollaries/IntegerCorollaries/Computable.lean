module
public import P.ExplicitAbcCorollaries.PrimrecConstants.FibCondition
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HfullNaturalRadical
public import P.ExplicitAbcCorollaries.PrimrecConstants.AdjoinRootZModCarrier
public import P.ExplicitAbcCorollaries.PrimrecConstants.PrimeLtOfLeOfNe
public import P.ExplicitAbcCorollaries.PrimrecConstants.HcongrZMod
public import P.ExplicitAbcCorollaries.PrimrecConstants.SuccModEqIffDvd
public import P.ExplicitAbcCorollaries.PrimrecConstants.EqZeroOrPosAbsurd
public import P.ExplicitAbcCorollaries.PrimrecConstants.FibCondition2
public import P.ExplicitAbcCorollaries.PrimrecConstants.PrimeFactorsFib
public import P.ExplicitAbcCorollaries.PrimrecConstants.PrimeFactorsIoc
public import P.ExplicitAbcCorollaries.PrimrecConstants.SqrtBoundSqrt
public import P.ExplicitAbcCorollaries.PrimrecConstants.HfullFib
public import P.ExplicitAbcCorollaries.PrimrecConstants.HexactHcount2
public import P.ExplicitAbcCorollaries.PrimrecConstants.HcountLogPos
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimrecToComp

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Arithmetic.IntegerAbcCorollaries

theorem computableInProof_21 {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K) :
    NonWallSunSunBound 10 (nonWallSunSunThreshold (K 63)) ∧ Computable nonWallSunSunThreshold :=
  ⟨fibCondition_3 hK hfullNaturalRadical primeFactorsFib primeFactorsIoc
      sqrtBoundSqrt
      (fibCondition_2 (hcongrZMod twoLeAIdentity primeLtOfLeOfNe)
        (eqZeroOrPosAbsurd_7 succModEqIffDvd))
      hfullFib hexactHcount_2 hcountLogPos,
    primrecToComp_2⟩

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
