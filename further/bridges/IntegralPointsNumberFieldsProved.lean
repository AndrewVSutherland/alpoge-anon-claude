import Statements.IntegralPointsNumberFields
import P.DiophantineApplications.CurveAndDistanceBounds.UniformBounds

namespace IntegralPointsNumberFieldsProof

theorem ht_agree : @IntegralPointsNumberFields.ht = @AbcStatement.ht := rfl

theorem IsIntegralAtGoodPlaces_agree :
    @IntegralPointsNumberFields.IsIntegralAtGoodPlaces = @Corollaries.Integral.IsIntegralAtGoodPlaces := rfl

theorem goodPlaceIntegralPoints_agree :
    @IntegralPointsNumberFields.goodPlaceIntegralPoints = @Corollaries.Integral.goodPlaceIntegralPoints := rfl

theorem NumberFieldIntegralPointsBound_agree :
    @IntegralPointsNumberFields.NumberFieldIntegralPointsBound =
      @Corollaries.Integral.NumberFieldIntegralPointsBound := rfl

theorem theoremProved : IntegralPointsNumberFields.Statement :=
  (congrFun NumberFieldIntegralPointsBound_agree fun g => ack 7 (g + 5)).mpr
    Arithmetic.CurveAndDistanceBounds.nfIntegralPoints_card_le

end IntegralPointsNumberFieldsProof
