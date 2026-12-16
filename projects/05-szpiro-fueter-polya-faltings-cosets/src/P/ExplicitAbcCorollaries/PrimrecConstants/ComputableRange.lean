module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.CardConditionRange
public import P.ExplicitAbcCorollaries.PrimrecConstants.PrimeFactorsRange
public import P.ExplicitAbcCorollaries.PrimrecConstants.EqZeroOrPosFactorial
public import P.ExplicitAbcCorollaries.PrimrecConstants.UnfoldNatAbs
public import P.ExplicitAbcCorollaries.IntegerCorollaries.UnfoldNatAbs
public import P.ExplicitAbcCorollaries.IntegerCorollaries.CardCondition
public import P.ExplicitAbcCorollaries.IntegerCorollaries.OneLePowMulLeMul
public import P.ExplicitAbcCorollaries.IntegerCorollaries.HlowerHcard
public import P.ExplicitAbcCorollaries.PrimrecConstants.HprodPush
public import P.ExplicitAbcCorollaries.PrimrecConstants.PrimrecConst
public import P.ExplicitAbcCorollaries.PrimrecConstants.PrimrecGtPrimrec

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries

theorem onePos_2 {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K) :
    NatAbsLogCondition (arithmeticExplicitInequalities_8 (K 0)) :=
  onePos_4 hK primeFactorsRange eqZeroOrPosFactorial_2
    unfoldNatAbs

theorem onePos_5 {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K) :
    NatAbsCondition_3 (arithmeticExplicitInequalities_10 (K 0)) :=
  onePos_3 hK primeFactorsRange unfoldNatAbs_2

theorem cardConditionRange {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K) :
    CardCondition_25 (rangeInProof_20 K) :=
  cardConditionRange_2 hK natAbsNatAbsPos cardCondition_37 oneLePowMulLeMul
    hlowerHcard hprodPush

theorem computableRange_3 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (arithmeticExplicitInequalities_8 (K 0)) ∧ Computable₂ (arithmeticExplicitInequalities_10 (K 0)) ∧
      Computable (rangeInProof_20 K) := by
  obtain ⟨hF, hP⟩ := primrecConst
  refine ⟨(hF.comp (Primrec.const (K 0)) Primrec.id).to_comp, ?_,
    primrecGtPrimrec.2 K hK⟩
  exact (hP.comp (Primrec.pair (Primrec.const (K 0)) Primrec.id)).to_comp

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
