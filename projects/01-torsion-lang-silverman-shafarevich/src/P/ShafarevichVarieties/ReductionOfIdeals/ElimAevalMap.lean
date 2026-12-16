import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData
import P.ShafarevichVarieties.ReductionOfIdeals.CastCoeffCMul
import P.ShafarevichVarieties.AlternantForms.KerLiftOneLe
set_option autoImplicit false

namespace ProjectiveVarieties.D
attribute [local irreducible] elimInr_3 elimInrMonomial aevalInProof in
theorem elimAevalMap : SmoothHypersurfacesBGtSummandData → MvPolynomialMatrixInlCondition → MvPolynomialCharZeroCondition_3 := by
  intro o ddImpl s N c d
  obtain ⟨t, ψ, k⟩ := LieMatrixCondition.elim o.aevalInProof o.globalInProof_3 s N c d
  obtain ⟨a, e, h⟩ := submonoidInProof.inrIdentity o.aevalInProof o.valueEqZero_11 o.smooth o.move o.globalInProof_12 s N c d
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => (h K y).1⟩, ddImpl N 1, fun K _ _ O y w g γ m => ?_⟩, fun K _ _ y => ⟨fun O => (k K O y).symm, fun γ => ((h K y).2 γ).1⟩⟩
  obtain ⟨u, hu⟩ := submonoidInProof.valueEqZero_14 O w m.1
  obtain ⟨v, hvImpl⟩ := submonoidInProof.valueEqZero_14 O w m.2
  exact (k K O _).1 (((h K y).2 _).2 O u v hu hvImpl ((k K O y).2 g))
end ProjectiveVarieties.D
