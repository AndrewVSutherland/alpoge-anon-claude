import P.PureShimuraBounds.EffectiveWitnesses.StarCondition
import P.PureShimuraBounds.EffectiveWitnesses.StarRingAutStar

set_option autoImplicit false
namespace PureShimuraBounds.ComplexityBounds.AutLinTheory
variable {F G : Sc}
theorem inlGtInr (h : WithTopCondition F G) (lin : CardCondition_2 F) (ssImpl : SSImpl F) : MvPolynomialMulIdentityCondition G := triPts h.1 h.2 lin ssImpl
theorem fullEqSingle (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (h : WithTopCondition F G) (lin : CardCondition_2 F) (zModIdentity_9 : GenNeBotCondition F) (tor : TorsionPointsIsOfFinAddOrder F) : PtsCondition G :=
  ptsCondition_3 aut h.1 h.2 lin (fun R n M l x b c => (zModIdentity_9 R (Fin n) b ((Fintype.card_fin n).trans_le c)).2 M l x) tor
end PureShimuraBounds.ComplexityBounds.AutLinTheory
