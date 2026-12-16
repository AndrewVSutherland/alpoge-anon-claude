import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.ReductionOfIdeals.CastCoeffCMul
set_option autoImplicit false

namespace ProjectiveVarieties.D
theorem submonoidSmoothMap : IdealIdentitySummandData → MvPolynomialMatrixInlCondition → MvPolynomialMvPolynomialCondition_5 := by
  intro o ddImpl N c d q
  obtain ⟨t, ψ, a, e, h⟩ := submonoidInProof.aevalEqValuationSubring o.subst o.smooth o.move o.summandInProof_3 N c d q (mvPolynomialInProof_385 N d q) fun _ => rfl
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => ((h K).2 y).1⟩, ddImpl N q, fun K _ _ O y w g γ m => ?_⟩, fun j => submonoidInProof.hom _, fun K _ _ => ⟨(h K).1, fun y => ⟨((h K).2 y).2.1, fun γ => (((h K).2 y).2.2 γ).1⟩⟩⟩
  obtain ⟨u, hu⟩ := submonoidInProof.valueEqZero_14 O w m.1
  obtain ⟨v, hvImpl⟩ := submonoidInProof.valueEqZero_14 O w m.2
  exact (((h K).2 _).2.1 O).2 ((((h K).2 y).2.2 _).2 O u v hu hvImpl ((((h K).2 y).2.1 O).1 g))
end ProjectiveVarieties.D
