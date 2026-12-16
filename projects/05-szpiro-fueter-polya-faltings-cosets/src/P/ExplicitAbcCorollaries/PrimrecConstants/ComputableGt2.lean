module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.ArithmeticExplicitInequalities3
public import P.ExplicitAbcCorollaries.PrimrecConstants.UnivConditionCondition
public import P.ExplicitAbcCorollaries.PrimrecConstants.ExistsCoprimeGcdPosOfPosLeft
public import P.ExplicitAbcCorollaries.IntegerCorollaries.CoprimeCondition
public import P.ExplicitAbcCorollaries.PrimrecConstants.GcdHgdef
public import P.ExplicitAbcCorollaries.PrimrecConstants.HABPowLeftInjective
public import P.ExplicitAbcCorollaries.PrimrecConstants.UnivGcd
public import P.ExplicitAbcCorollaries.PrimrecConstants.VecZeroMaxChoice
public import P.ExplicitAbcCorollaries.PrimrecConstants.SubgroupHcoordEach
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition2

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

open AbcStatement Corollaries

theorem gcdHgdefUnivGcd {K : ℕ → ℕ} {κ C : ℕ} (hK : NaturalInequalityAtCondition K)
    (hN : UnivGcdCondition_3 4 κ C) : ArithmeticExplicitInequalities_5 (arithmeticExplicitInequalities_16 (K 0) κ C) :=
  arithmeticExplicitInequalities_33 existsCoprimeGcdPosOfPosLeft coprimeCondition gcdHgdef
    hAHB_2 univGcd_4 hAHB subgroupHcoordEach hK hN

theorem arithmeticInProof_328 {K : ℕ → ℕ} {κ C : ℕ} (hK : NaturalInequalityAtCondition K)
    (hN : UnivGcdCondition_3 4 κ C) : Arithmetic.IntegerAbcCorollaries.ArithmeticCondition_501 :=
  ⟨_, gcdHgdefUnivGcd hK hN⟩

theorem computableGt_205 :
    Computable fun p : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_16 p.1 p.2.1 p.2.2 :=
  computableCondition_90

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
