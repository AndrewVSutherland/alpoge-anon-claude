import P.BombieriLangHeights.ExplicitHeights.LinearIndependentIdentity
import P.BombieriLangHeights.ExplicitHeights.LeRflExistsMax
import P.BombieriLangHeights.ExplicitHeights.ExistsElim
import P.BombieriLangHeights.ExplicitHeights.AlgebraicIndependentSized
import P.BombieriLangHeights.ExplicitHeights.HqAeval
import P.BombieriLangHeights.ExplicitTowerBounds.HgHgg
import P.BombieriLangHeights.ExplicitHeights.HGGHmono
import P.BombieriLangHeights.ExplicitHeights.HGGHcard
import P.BombieriLangHeights.ExplicitHeights.HcountDiscr
import P.BombieriLangHeights.ExplicitHeights.PairCondition3
import P.BombieriLangHeights.ExplicitHeights.UnivCondition
import P.BombieriLangHeights.ExplicitHeights.DegHspan
import P.BombieriLangHeights.ExplicitHeights.ComputableLiftArithmetic

noncomputable section
namespace Arithmetic.ExplicitHeights

open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives AbcStatement

theorem computableCurves_2 (hcardToFinset : HeightTransferImpl.LiftCondition_25) (transfer : HeightTransferImpl.LiftCondition_30)
    (sections : LangImpl.LangCondition_6) (computableConst : ComputableJumpCondition)
    (centerInvariant_2 : ValuationConditionAckCondition) : ArithmeticCondition_14 :=
  (linearIndependentIdentity hcardToFinset transfer sections computableConst leRflExistsMax algebraicIndependentSized hqAeval hgHgg
    hGGHmono hGGHcard_4 hcountDiscr).1 centerInvariant_2

theorem computableCurves (hcardToFinset : HeightTransferImpl.LiftCondition_25) (transfer : HeightTransferImpl.LiftCondition_30)
    (sections : LangImpl.LangCondition_6) (computableConst : ComputableJumpCondition)
    (centerInvariant_2 : ValuationConditionJumpAckCondition) : CosSinDistCondition :=
  (linearIndependentIdentity hcardToFinset transfer sections computableConst leRflExistsMax algebraicIndependentSized hqAeval hgHgg
    hGGHmono hGGHcard_4 hcountDiscr).2 centerInvariant_2

theorem pairCondition_9 (h : ArithmeticCondition_14) : PairCondition_4 ∧ PairAlgebraicIndependentCondition_3 :=
  ⟨(pairCondition_2 existsElim jumpVojtaConst).1 h.2.1, (pairCondition_2 existsElim jumpVojtaConst).2.2 h.2.2.1⟩

theorem framesAmbient (good : ValuationCondition effectiveFormJump_3) (h : CosSinDistCondition) : PairCondition_3 :=
  (pairCondition_2 existsElim effectiveFormJump_3).2.1 good h.2.1

theorem namedBound (named : TangentFormHeights.ExplicitInequalitiesImpl) (bound : TangentFormHeights.UnivCondition_4)
    (h : IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 ackValuationIdentity fun g d => ackValuationIdentity (g + d)) : ComputableLiftArithmeticCondition :=
  ⟨computableInProof_31, computableLiftArithmetic, liftArithmeticUniv univCondition_2 named bound h⟩

end Arithmetic.ExplicitHeights
