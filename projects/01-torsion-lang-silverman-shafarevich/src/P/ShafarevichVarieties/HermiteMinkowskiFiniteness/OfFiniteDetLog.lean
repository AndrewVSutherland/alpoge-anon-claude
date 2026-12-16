import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MonodromyEvalConditionGenerationData
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.Trans

set_option autoImplicit false
namespace SmoothHypersurfaces

theorem ofFiniteDetLog : IsOpenCondition_2 := fun _ _ G _ _ _ _ _ _ _ _ _ h =>
  have := Fintype.ofFinite G
  ⟨fun t ht => AlgebraicNumbersProjCondition.detLog h.transcendentalInProof_31 h.fixed t fun φ g e => h.free φ g (e ▸ ht), fun φ ψ _ e => AlgebraicNumbersProjCondition.trans h.fixed φ ψ e⟩

end SmoothHypersurfaces
