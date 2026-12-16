module
public import P.EffectiveHeightBounds.SkolemAndPositivity.HCompComputableGt
public import P.EffectiveHeightBounds.SkolemAndPositivity.ReduceDIteFindSpec
public import P.EffectiveHeightBounds.SkolemAndPositivity.HcardCard
public import P.EffectiveHeightBounds.SkolemAndPositivity.HkillLin
public import P.EffectiveHeightBounds.SkolemAndPositivity.MulCommMapMul
public import P.EffectiveHeightBounds.SkolemAndPositivity.ArithmeticRoth
public import P.EffectiveHeightBounds.SkolemAndPositivity.OneBoundNormEmbeddingEq
public import P.EffectiveHeightBounds.SkolemAndPositivity.HcoeffHlead
public import P.EffectiveHeightBounds.SkolemAndPositivity.HRootHlast
public import P.EffectiveHeightBounds.SkolemAndPositivity.RecSeqLast
public import P.EffectiveHeightBounds.SkolemAndPositivity.PrimrecGtOfEq
public import P.EffectiveHeightBounds.SkolemAndPositivity.RecSeqIterateSuccApply
public import P.EffectiveHeightBounds.SkolemAndPositivity.RevRevMonic
public import P.EffectiveHeightBounds.SkolemAndPositivity.ArithmeticRoth2
public import P.EffectiveHeightBounds.SkolemAndPositivity.SkolemPeriodFactorialPos
public import P.EffectiveHeightBounds.SkolemAndPositivity.ComputableComputableGt
public import P.EffectiveHeightBounds.SkolemAndPositivity.HboundUnfold
public import P.EffectiveHeightBounds.SkolemAndPositivity.HlastRev
public import P.EffectiveHeightBounds.SkolemAndPositivity.FactorialPosRecSeq
public import P.EffectiveHeightBounds.SkolemAndPositivity.Computable

@[expose] public section

namespace Arithmetic.Roth.Subspace

theorem hRootHcardCard_2 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ComputableConditionSkolemZeros A C :=
  hRootInProof_2 arithmeticRoth_50 mulCommMapMul recSeqLast revRevMonic
    hcardCard_6 hRootHlast hcoeffHlead oneBoundNormEmbeddingEq
    hkillLin skolemPeriodFactorialPos hlastRev recSeqIterateSuccApply
    factorialPosRecSeq A C

theorem hRootHcardCard (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ComputableConditionSkolemBound A C :=
  hRootInProof arithmeticRoth_50 mulCommMapMul recSeqLast revRevMonic
    hcardCard_6 hRootHlast hcoeffHlead oneBoundNormEmbeddingEq
    hkillLin skolemPeriodFactorialPos hlastRev recSeqIterateSuccApply
    factorialPosRecSeq
    arithmeticRoth_97 A C

theorem hcardCardHkillLin_2 : ArithmeticRothCondition_44 :=
  hCompComputableGt arithmeticRoth_50 mulCommMapMul recSeqLast revRevMonic
    hcardCard_6 hRootHlast hcoeffHlead oneBoundNormEmbeddingEq
    hkillLin skolemPeriodFactorialPos hlastRev recSeqIterateSuccApply
    factorialPosRecSeq
    arithmeticRoth_97 computableComputableGt

theorem hcardCardHkillLin_3 : SkolemDecidableCondition :=
  hRootHComp arithmeticRoth_50 mulCommMapMul recSeqLast revRevMonic
    hcardCard_6 hRootHlast hcoeffHlead oneBoundNormEmbeddingEq
    hkillLin skolemPeriodFactorialPos hlastRev recSeqIterateSuccApply
    factorialPosRecSeq
    arithmeticRoth_97 computableComputableGt primrecGtOfEq
    hboundUnfold

theorem hcardCardHkillLin : SkolemZeroSetCondition :=
  hCompComputableGt_2 arithmeticRoth_50 mulCommMapMul recSeqLast revRevMonic
    hcardCard_6 hRootHlast hcoeffHlead oneBoundNormEmbeddingEq
    hkillLin skolemPeriodFactorialPos hlastRev recSeqIterateSuccApply
    factorialPosRecSeq
    computableComputableGt primrecGtOfEq computableInProof_18

theorem arithmeticRoth_104 : SkolemBoundCondition := reduceDIteFindSpec

end Arithmetic.Roth.Subspace
