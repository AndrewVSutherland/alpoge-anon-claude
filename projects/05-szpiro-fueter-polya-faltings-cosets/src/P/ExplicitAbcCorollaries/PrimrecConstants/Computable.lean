module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.ArithmeticExplicitInequalities2
public import P.ExplicitAbcCorollaries.PrimrecConstants.PrimeFactorsFactorization
public import P.ExplicitAbcCorollaries.PrimrecConstants.OneLePowHz
public import P.ExplicitAbcCorollaries.PrimrecConstants.IccFilter
public import P.ExplicitAbcCorollaries.IntegerCorollaries.OnePosCoprimeOneRight
public import P.ExplicitAbcCorollaries.PrimrecConstants.CastNonnegRpowMu
public import P.ExplicitAbcCorollaries.IntegerCorollaries.CastNonnegLeTrans
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableConst

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries Arithmetic.IntegerAbcCorollaries

theorem iccFilter_4 {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K) :
    PrimeConditionNcardCondition (arithmeticExplicitInequalities_14 K) :=
  hKNaturalInequalityAt hK primeFactorsFactorization_3 (iccFilter_2 oneLePowHz) onePosCoprimeOneRight
    castNonnegRpowMu

theorem arithmeticExplicitInequalities_40 {K : ℕ → ℕ} (hK : NaturalInequalityAtCondition K) :
    ArithmeticExplicitInequalities (arithmeticExplicitInequalities_21 K) :=
  arithmeticExplicitInequalities_43 hK castNonnegLeTrans

theorem computableInProof_28 {K : ℕ → ℕ} (hK : Computable K) :
    Computable (arithmeticExplicitInequalities_14 K) :=
  computableConst_3 K hK

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
