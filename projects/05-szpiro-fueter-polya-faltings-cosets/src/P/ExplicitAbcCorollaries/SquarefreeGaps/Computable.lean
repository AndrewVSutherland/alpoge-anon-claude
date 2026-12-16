module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.ArithmeticExplicitInequalities2
public import P.ExplicitAbcCorollaries.SquarefreeGaps.PrimeIcc
public import P.ExplicitAbcCorollaries.SquarefreeGaps.DvdIntroLeft
public import P.ExplicitAbcCorollaries.SquarefreeGaps.HcardHBdef
public import P.ExplicitAbcCorollaries.SquarefreeGaps.EmptySubsetOneLeProd
public import P.ExplicitAbcCorollaries.SquarefreeGaps.SquarefreeCondition
public import P.ExplicitAbcCorollaries.SquarefreeGaps.ProdPosPowPos
public import P.ExplicitAbcCorollaries.SquarefreeGaps.HMdefOneLeFloorIff
public import P.ExplicitAbcCorollaries.SquarefreeGaps.SInfLeLeAntisymm
public import P.ExplicitAbcCorollaries.SquarefreeGaps.SqrtRange
public import P.ExplicitAbcCorollaries.SquarefreeGaps.UnfoldSumNbij
public import P.ExplicitAbcCorollaries.SquarefreeGaps.HJdef2
public import P.ExplicitAbcCorollaries.SquarefreeGaps.OneBoundHtpos
public import P.ExplicitAbcCorollaries.SquarefreeGaps.MulIdentityDivNonneg
public import P.ExplicitAbcCorollaries.SquarefreeGaps.NcardCondition
public import P.ExplicitAbcCorollaries.SquarefreeGaps.FactorialCondition
public import P.ExplicitAbcCorollaries.SquarefreeGaps.PrimeNcardBound
public import P.ExplicitAbcCorollaries.SquarefreeGaps.HdiffHN
public import P.ExplicitAbcCorollaries.SquarefreeGaps.SquarefreePush
public import P.ExplicitAbcCorollaries.SquarefreeGaps.IccIdentityAddDiv
public import P.ExplicitAbcCorollaries.SquarefreeGaps.SumFilterAddSumFilterNotAddLeAdd
public import P.ExplicitAbcCorollaries.SquarefreeGaps.HsplitHtail
public import P.ExplicitAbcCorollaries.SquarefreeGaps.CauchySeqMetric
public import P.ExplicitAbcCorollaries.SquarefreeGaps.ComputableCondition2

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

theorem primeIccHdiffHN {c : ℕ → ℕ → ℕ} (hc : NaturalRadicalIocCondition c) :
    SquarefreeGapMomentRate c :=
  arithmeticExplicitInequalities_47 hc hJdef_2 primeIcc dvdIntroLeft
    hcardHBdef emptySubsetOneLeProd oneBoundHtpos squarefreeCondition prodPosPowPos hMdefOneLeFloorIff
    mulIdentityDivNonneg ncardCondition_2 factorialCondition_7 primeNcardBound sInfLeLeAntisymm
    sqrtRange hdiffHN squarefreePush unfoldSumNbij iccIdentityAddDiv sumFilterAddSumFilterNotAddLeAdd
    hsplitHtail cauchySeqMetric

theorem computableInProof_27 {c : ℕ → ℕ → ℕ} (hc : Computable₂ c) :
    Computable₂ (squarefreeGapRate c) :=
  computableCondition_44 c hc

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
