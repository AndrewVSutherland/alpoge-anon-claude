import P.BombieriLangHeights.GeneralTypeModels.Arithmetic
import P.BombieriLangHeights.DivisorialModels.SchemeSetting
import P.BombieriLangHeights.DivisorialModels.SupportCoeff
import P.BombieriLangHeights.DivisorialModels.EvalIdentityAeval
import P.BombieriLangHeights.DivisorialModels.HcompHdense
import P.BombieriLangHeights.DivisorialModels.Sublattice
import P.BombieriLangHeights.DivisorialModels.EqRatCastIsUnit
import P.BombieriLangHeights.DivisorialModels.LtIffLeAndNeOneLeValIff
import P.BombieriLangHeights.DivisorialModels.MvPolynomial
import P.BombieriLangHeights.DivisorialModels.NeZeroEqOrNe
import P.BombieriLangHeights.DivisorialModels.OptionEquivLeftAeval
import P.BombieriLangHeights.DivisorialModels.UpdateIdentity
import P.BombieriLangHeights.DivisorialModels.HspanHz
import P.BombieriLangHeights.DivisorialModels.EmptySumEmpty
import P.BombieriLangHeights.DivisorialModels.ModMonomialCoeffModMonomialOfLe
import P.BombieriLangHeights.DivisorialModels.TrailingCoeffUpdateApply
import P.BombieriLangHeights.DivisorialModels.LiftCondition
import P.BombieriLangHeights.DivisorialModels.HPdimTHcard
import P.BombieriLangHeights.DivisorialModels.AlgOfSize
import P.BombieriLangHeights.DivisorialModels.KeyMatrixDet
import P.BombieriLangHeights.DivisorialModels.HgoodProper
import P.BombieriLangHeights.DivisorialModels.LiftCondition2
import P.BombieriLangHeights.DivisorialModels.IndepCardLeOfInjective
import P.BombieriLangHeights.DivisorialModels.PowBoundHg
import P.BombieriLangHeights.DivisorialModels.IteEqRightOfEqFalseEqFalse
import P.BombieriLangHeights.DivisorialModels.ErrLogNonneg
import P.BombieriLangHeights.DivisorialModels.ErrDual
import P.BombieriLangHeights.DivisorialModels.GenHasTrdeg
import P.BombieriLangHeights.DivisorialModels.RelevantExistsPrimitiveElement

namespace Arithmetic.DivisorialModels
open Arithmetic.V Arithmetic.V.EffectiveForm

theorem filterInProof_2 : BirationalData :=
  ⟨schemeSetting_4, factorialVars, evalIdentityAeval, hcompHdense, sizeBoundDownMap,
    eqRatCastIsUnit, hliftHO, topInjMap, neZeroEqOrNe, optionEquivLeftAeval,
    updateIdentity_6, hspanHz, dualHmonic, hspanHstar, hcomapEqHspan,
    liftCondition_43, hPdimTHcard, algOfSize_17, keyMatrixDet, hgoodProper,
    liftCondition_50, indepCardLeOfInjective_2, powBoundHg, errInProof_5, errLogNonneg,
    errDual, genHasTrdeg⟩

theorem localResolutionDataNeZero : ExplicitInequalitiesImpl := explicitInequalities_5 filterInProof_2

theorem ackGt_36 : RegularConditionCondition fun g => ack 17 (g + 5) := by
  intro g P T m k N f p q hf hd hp hq F _ _ y hy
  refine (localResolutionDataNeZero.1.2.1 g P T m k N f p q hf hd hp hq F y hy).imp
    (ExplicitHeights.LiftLangCondition.exceptionalInProof (ackBound_18 g)) fun h => h.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ackBound_18 _))
    (add_nonneg zero_le_one (ExplicitHeights.LiftLangCondition.logNonneg F))

theorem langVojtaWith_ack : LangVojtaWith fun g => ack 17 (g + 5) := by
  intro g P T m f hf hd hi F _ _ y hy
  refine (localResolutionDataNeZero.1.2.2.1 g P T m f hf hd hi F y hy).imp
    (ExplicitHeights.LiftLangCondition.exceptionalInProof (ackBound_18 g)) fun h => h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ackBound_18 _)) (ExplicitHeights.PairLiftTheory.valueNonneg_40 P y)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ackBound_18 _))
      (add_nonneg zero_le_one (ExplicitHeights.LiftLangCondition.logNonneg F))

theorem bombieriLangWith_ack : SchemeSetting.BombieriLangWith fun g => ack 17 (g + 5) := by
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf hbig F _ _ _ x hx hxb
  refine (localResolutionDataNeZero.1.2.2.2 g k θ V b hb n m T f hθ hg ht hw hf hbig F x hx hxb).imp
    (ExplicitHeights.LiftLangCondition.exceptionalInProof (ackBound_18 g)) fun h => h.trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ackBound_18 _))
    (add_nonneg zero_le_one (ExplicitHeights.LiftLangCondition.logNonneg F))

theorem bombieriLang : SchemeSetting.BombieriLang := SchemeSetting.relevantExistsPrimitiveElement _ bombieriLangWith_ack

end Arithmetic.DivisorialModels
