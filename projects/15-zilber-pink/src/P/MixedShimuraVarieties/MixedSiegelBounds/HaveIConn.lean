import P.MixedShimuraVarieties.MixedSiegelBounds.SpanMonoAll
import P.MixedShimuraVarieties.MixedSiegelBounds.OfAssociativeAlgebraOfAssociativeRing

set_option autoImplicit false

namespace MixedSiegelBounds.G
open OptimalSubvarieties

theorem haveIConn (al : InfinitePlaceSpecCondition 9) (sz : ∀ g M r 𝔲 (D : distLeAdd g r M 𝔲) R, subringInProof 9 g M → repEqTop g r M R →
    D.EncArrTopEncData (detEqUniv g r) (SiegelOptimalBounds.E 9 R)) : SubringCharZeroCondition_3 := fun g M l =>
  ⟨l.arithmeticAllDegreesForm_3, l.mono (by norm_num) le_rfl, fun r 𝔲 D => ⟨(al g M l r 𝔲 D).1, fun R h => sz g M r 𝔲 D R l h⟩⟩

end MixedSiegelBounds.G
