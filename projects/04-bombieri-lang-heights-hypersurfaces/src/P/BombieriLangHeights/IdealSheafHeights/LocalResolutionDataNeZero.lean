module
public import P.BombieriLangHeights.IdealSheafHeights.ExplicitInequalities
public import P.BombieriLangHeights.IdealSheafHeights.HunitNotLt
public import P.BombieriLangHeights.IdealSheafHeights.LiftCondition
public import P.BombieriLangHeights.IdealSheafHeights.Derivation
public import P.BombieriLangHeights.IdealSheafHeights.HliftBGt
public import P.BombieriLangHeights.IdealSheafHeights.BGtFactor
public import P.BombieriLangHeights.IdealSheafHeights.LiftCondition2
public import P.BombieriLangHeights.IdealSheafHeights.DualHcard
public import P.BombieriLangHeights.IdealSheafHeights.BGtAlg
public import P.BombieriLangHeights.IdealSheafHeights.LiftFinsumNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.CharZeroIntermediateFieldCondition_4
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.ExplicitHeights

theorem filterInProof_2 : BirationalData :=
  ⟨hunitNotLt_2, liftCondition_71, imageIntermediateField, hliftBGt, bGtFactor, liftCondition_139, dualHcard,
    bGtAlg, liftInProof_21⟩

theorem localResolutionDataNeZero (k : DualDualConditionExpansionData) (weak : ArithmeticCondition_14) (elimInProof_3 : ExplicitHeights.CosSinDistCondition) (w : ValuationConditionAckCondition) (e : ValuationConditionJumpAckCondition) : ExplicitInequalitiesImpl :=
  explicitInequalities k filterInProof_2 weak elimInProof_3 w e

end Arithmetic.CharZeroIntermediateFieldCondition_4
