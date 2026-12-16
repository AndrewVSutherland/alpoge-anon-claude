import P.EffectiveLogDerivatives.AckermannBounds.HconstJump
import P.EffectiveLogDerivatives.IteratedJumpBounds.ArithmeticVojtaEffective
import P.EffectiveLogDerivatives.IteratedJumpBounds.ArithmeticVariants
import P.EffectiveLogDerivatives.IteratedJumpBounds.ArithmeticVariants2
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGJump2
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGJump
import P.EffectiveVojtaInequality.SizedFunctionFields.HGJump
import P.EffectiveLogDerivatives.IteratedJumpBounds.JumpLattice
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGCutUniv
import P.EffectiveVojtaInequality.SizedFunctionFields.HcalcHG
import P.EffectiveLogDerivatives.IteratedJumpBounds.SizeHG
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGValuationCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGLeadGcongr
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGHGGLead
import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition2
import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition3
import P.EffectiveLogDerivatives.AckermannBounds.AckMonoRightAddLeAddRight
import P.EffectiveLogDerivatives.AckermannBounds.ComputableCondition
import P.EffectiveLogDerivatives.AckermannBounds.AckBoundAck
import P.EffectiveLogDerivatives.IteratedJumpBounds.AckCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGLoc
import P.EffectiveLogDerivatives.IteratedJumpBounds.LocFree
import P.EffectiveLogDerivatives.IteratedJumpBounds.LocFree2
import P.EffectiveLogDerivatives.IteratedJumpBounds.BaseHG2
import P.EffectiveLogDerivatives.IteratedJumpBounds.BaseHG
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGJump3
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGLocal
import P.EffectiveLogDerivatives.IteratedJumpBounds.Arithmetic
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGWeak
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGArithmetic
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGHgood
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGBGt
import P.EffectiveLogDerivatives.IteratedJumpBounds.LeRflArithmetic
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGLeRfl
import P.EffectiveLogDerivatives.IteratedJumpBounds.ValuationConditionSubringMonomial
import P.EffectiveLogDerivatives.IteratedJumpBounds.HGKernel
import P.EffectiveLogDerivatives.AckermannBounds.HcardInl
import P.EffectiveLogDerivatives.IteratedJumpBounds.ComputableCondition2
import P.EffectiveLogDerivatives.IteratedJumpBounds.LangCondition4

namespace Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
open Arithmetic.V.EffectiveLogDerivatives

theorem goodHGArithmeticVariants : ValuationConditionAckCondition :=
  goodHG arithmeticVariants_24 arithmeticVariants_30 hGJump_4 (hGJump_3 hGJump_4)
    (hGJump arithmeticVojtaEffective hGJump_4) jumpLattice hGCutUniv (hcalcHG arithmeticVojtaEffective)
    (sizeHG arithmeticVojtaEffective) (hGValuationCondition arithmeticVojtaEffective) hGLeadGcongr hGHGGLead langCondition_16
    (langCondition_18 arithmeticVojtaEffective hGJump_4) ackMonoRightAddLeAddRight computableCondition_39 ackBoundAck

theorem blocksQuotHcardInl : ValuationLiftCondition := blocksQuot hcardInl

theorem hconstJumpBaseHG : ValuationConditionJumpAckCondition :=
  hconstJump (ackCondition_9 goodHGArithmeticVariants) computableCondition_81 hGLoc locFree_2 locFree
    (baseHG (baseHG_2 locFree)) (hGJump_2 (baseHG (baseHG_2 locFree)))
    (hGLocal (baseHG (baseHG_2 locFree)))
    (arithmeticInProof_259 (baseHG (baseHG_2 locFree)) blocksQuotHcardInl)
    (hGWeak (baseHG (baseHG_2 locFree)) langCondition_15) hGArithmetic hGHgood hGBGt
    leRflArithmetic hGLeRfl valuationConditionSubringMonomial hGKernel

end Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory
