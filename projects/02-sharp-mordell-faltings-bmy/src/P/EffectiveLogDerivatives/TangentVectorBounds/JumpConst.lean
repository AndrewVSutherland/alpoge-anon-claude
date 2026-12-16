import P.EffectiveLogDerivatives.TangentVectorBounds.ExplicitInequalities
import P.EffectiveLogDerivatives.TangentVectorBounds.IdealMembership
import P.EffectiveLogDerivatives.TangentVectorBounds.SumApply
import P.EffectiveLogDerivatives.TangentVectorBounds.MonoLevel
import P.EffectiveLogDerivatives.TangentVectorBounds.PadicNormSumLe
import P.EffectiveLogDerivatives.TangentVectorBounds.ValuationConditionHg
import P.EffectiveLogDerivatives.TangentVectorBounds.HcardNeIff
import P.EffectiveLogDerivatives.TangentVectorBounds.BaseAdjoin
import P.EffectiveLogDerivatives.TangentVectorBounds.DsimpDIdentity
import P.EffectiveLogDerivatives.TangentVectorBounds.LiftCondition3
import P.EffectiveLogDerivatives.TangentVectorBounds.PolynomialMvPolynomial
import P.EffectiveLogDerivatives.TangentVectorBounds.Matrix2
import P.EffectiveLogDerivatives.TangentVectorBounds.DualBGt
import P.EffectiveLogDerivatives.TangentVectorBounds.HGGFinrank
import P.EffectiveLogDerivatives.TangentVectorBounds.AlgebraicClosureAlgebraMapMap
import P.EffectiveLogDerivatives.TangentVectorBounds.FinitePlaceMaximalIdeal

namespace Arithmetic.TangentVectorBounds

open Arithmetic.V.EffectiveForm

theorem filterInProof_2 : BirationalData :=
  ⟨vertHkill, matrixCastAdd, elimInProof_99, dsimpDIdentity, finitePlaceMaximalIdeal, liftCondition_141,
    monoLevel_2, dualBGt_2, valuationConditionHg, iterateOne, baseAdjoin, hGGFinrank,
    hcardNeIff, algebraicClosureAlgebraMapMap⟩

theorem localResolutionDataNeZero : ExplicitInequalitiesImpl := explicitInequalities_5 filterInProof_2

theorem jumpConst : NumberFieldFinrankCondition_22 (jump const) :=
  have lift : ∀ G, ValuationCondition G → Lift G (jump G) := fun _ h => ⟨h, h.powLeJump (i := 1) (by norm_num)⟩
  explicitBounds_15 _ _ (lift _ (Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory.hconstJumpBaseHG.1.valuationConditionEffectiveForm 4)) localResolutionDataNeZero.2.2.1

end Arithmetic.TangentVectorBounds
