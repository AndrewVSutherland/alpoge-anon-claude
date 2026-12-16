import P.EffectiveVojtaInequality.HeightBounds.AbvHmaxt
import P.EffectiveVojtaInequality.HeightBounds.LeadAbv
import P.EffectiveVojtaInequality.HeightBounds.LeadAbv2
import P.EffectiveVojtaInequality.HeightBounds.LeadCard4
import P.EffectiveVojtaInequality.HeightBounds.LeadLeRfl
import P.EffectiveVojtaInequality.HeightBounds.LeadCard2

namespace Arithmetic.TangentFormHeights

theorem leadCard_4 : SystemLeadCondition_8 :=
  ValuationConditionCondition.leadCard_3 (ValuationConditionCondition.leadCard_2 (ValuationConditionCondition.leadAbv_2 (ValuationConditionCondition.leadAbv ValuationConditionCondition.abvHmaxt)))
    (ValuationConditionCondition.leadLeRfl (ValuationConditionCondition.leadAbv_2 (ValuationConditionCondition.leadAbv ValuationConditionCondition.abvHmaxt)))

end Arithmetic.TangentFormHeights
