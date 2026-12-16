import P.PureShimuraBounds.PolydiscPointCounting.AnalyticOnNhdTail
import P.PureShimuraBounds.PolydiscPointCounting.AevalIdentity

set_option autoImplicit false
namespace PureShimuraBounds.PolydiscPointCounting.TransLeTransEqTheory

theorem cardEqNatDegree : PolynomialSubringCondition := fun a _ _ _ P p hA hD => (aevalIdentity_13 a P p hA hD).imp fun _ h =>
  ⟨fun w m => (h w m).1, fun w m => ⟨(h w m).2.1, Set.ext_iff.1 (h w m).2.2⟩⟩

end PureShimuraBounds.PolydiscPointCounting.TransLeTransEqTheory
