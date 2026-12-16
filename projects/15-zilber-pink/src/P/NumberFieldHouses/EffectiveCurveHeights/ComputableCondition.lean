import P.NumberFieldHouses.HomogeneousProjections.CardBoundHmonoHR
import P.NumberFieldHouses.EffectiveCurveHeights.FoundationsLemmas
import P.NumberFieldHouses.EffectiveCurveHeights.PowerBasisAdjoinRoot
import P.NumberFieldHouses.EffectiveCurveHeights.LamData
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic3
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic2
import P.NumberFieldHouses.EffectiveCurveHeights.NatAdd
import P.NumberFieldHouses.EffectiveCurveHeights.AntidiagonalHouse
import P.NumberFieldHouses.IntegralPointsAllDegrees.Arithmetic
import P.NumberFieldHouses.EffectiveCurveHeights.EvalWittVector
import P.NumberFieldHouses.EffectiveCurveHeights.Computable
import P.NumberFieldHouses.EffectiveCurveHeights.ComputableCondition2
import P.NumberFieldHouses.EffectiveCurveHeights.FormMonic
import P.EffectiveVojtaInequality.RestrictionOfScalars.AbcStatementComputableRelativeAbc
import P.EffectiveVojtaInequality.RestrictionOfScalars.KeyTower
import P.EffectiveVojtaInequality.RestrictionOfScalars.CoeffIdentityComputable

namespace Arithmetic.D
open E

theorem submoduleMono_2 : PrimeMvPolynomialCondition_2 := cardBoundHmonoHR (lamData submoduleMono_3 finrankBoundIsHomogeneous)

def arithmeticFactorial (isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  arithmeticInProof_8 (arithmeticInProof_44 (arithmeticInProof_33 factorialInProof_14) isAdicCompleteIdeal) (arithmeticInProof_26 (arithmeticInProof_38 factorialInProof_14) arithmeticInProof_31)
    (arithmeticAbelianHeights_9 factorialInProof_14)

theorem hcoefExp_2 {isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ} (hq : NumberFieldFinrankCondition_70 isAdicCompleteIdeal) : NumberFieldFinrankCondition_56 (arithmeticFactorial isAdicCompleteIdeal) :=
  h1H3 (lamFinrankPos factorialInProof_106) hq (fun h2 hr hs => hstrictPullbackRangeConst_3 h2 hr hs)
    (hstrictPullbackRangeConst_2 finiteDimensionalLinearMap hcoefExp algebraMapSubmatrix primePrime natDegreeNatDegreeMul)

def constantZeroBlockSize_3 (isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := MvPolynomialTotalDegreeCondition_5 constantZero blockSize (arithmeticFactorial isAdicCompleteIdeal)

theorem constantZeroBlockSize_4 {isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ} (hq : NumberFieldFinrankCondition_70 isAdicCompleteIdeal) : ArithmeticCondition_5 (constantZeroBlockSize_3 isAdicCompleteIdeal) :=
  blockSizeInProof_2 constantZeroInProof blockSizeInProof (hcoefExp_2 hq) submoduleMono_2 hdimLeCore

theorem arithmeticCondition_143 {isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ} (hq : NumberFieldFinrankCondition_70 isAdicCompleteIdeal) : ArithmeticCondition_12 :=
  fun a N d => ⟨_, constantZeroBlockSize_4 hq a N d⟩

theorem computableConstantZero : Computable constantZero :=
  PosMatrixSubData.arithmeticInProof_105.2 _ _ ConstantFamily.ncardCard_2 PosMatrixSubData.arithmeticInProof_105.1

def ComputableCondition_104 : Prop := ∀ isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ, Computable (fun q : ℕ × ℕ × ℕ => isAdicCompleteIdeal q.1 q.2.1 q.2.2) →
  Computable (fun q : ℕ × ℕ × ℕ => arithmeticFactorial isAdicCompleteIdeal q.1 q.2.1 q.2.2)

theorem computableCondition_67 {isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ} (hq : NumberFieldFinrankCondition_70 isAdicCompleteIdeal) (hc : ComputableCondition_104)
    (hComputableGt_7 : Computable (fun q : ℕ × ℕ × ℕ => isAdicCompleteIdeal q.1 q.2.1 q.2.2)) : ComputableCondition_14 :=
  computableCondition_73 computableInProof_49 computableConstantZero (PosMatrixSubData.coeffIdentityComputable PosMatrixSubData.primrecUnpaired PosMatrixSubData.coeffIdentityPrimrec) (hc isAdicCompleteIdeal hComputableGt_7) constantZeroInProof
    blockSizeInProof (hcoefExp_2 hq) submoduleMono_2 hdimLeCore

theorem computableCondition_60 {isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ} (hq : NumberFieldFinrankCondition_70 isAdicCompleteIdeal) : AdjoinRootSupportTheory.ComputableCondition_72 :=
  AdjoinRootSupportTheory.computableCondition_31 (arithmeticCondition_143 hq)

theorem computableCondition_51 {isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ} (hq : NumberFieldFinrankCondition_70 isAdicCompleteIdeal) (hc : ComputableCondition_104)
    (hComputableGt_7 : Computable (fun q : ℕ × ℕ × ℕ => isAdicCompleteIdeal q.1 q.2.1 q.2.2)) : AdjoinRootSupportTheory.ComputableCondition_83 :=
  AdjoinRootSupportTheory.computableCondition_49 (computableCondition_67 hq hc hComputableGt_7)

end Arithmetic.D
