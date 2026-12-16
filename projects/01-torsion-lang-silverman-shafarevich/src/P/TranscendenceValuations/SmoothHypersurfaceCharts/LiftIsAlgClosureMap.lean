import P.TranscendenceValuations.SmoothHypersurfaceCharts.FieldsAtlasGermToFrameData
import P.TranscendenceValuations.SmoothHypersurfaceCharts.EssFiniteTypeFoldr
set_option autoImplicit false

namespace ProjectiveVarieties.K
open Set IntermediateField SupportEqEmptyIffNcardEqZeroTheory

theorem liftIsAlgClosureMap : SmoothHypersurfacesProjectiveData → FlatIntermediateFieldCondition := fun o k E _ _ _ _ n r z D η f l _ h => by
  have := fg_top_iff.1 f.fg
  have : CharZero (coeffEqSupport η) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have d := fun S y => ((o.smoothHypersurfaces (coeffEqSupport η) E).1 S y).1
  obtain ⟨y, t⟩ := linearIndependentMemSubmodule η f.tb l (fun g => (h g).elim fun P u => flat η u.1 u.2) d
  obtain ⟨D', u, -⟩ := (o.vEqZero (coeffEqSupport η) E (fg_top_iff.2 (.of_comp k _ E)) (Fin r) y t).1
  exact ⟨coeffEqSupport η, y, D', fun _ m => m, fg_top_iff.2 (intermediateFieldGt _ f.tb), fun a m => mem_bot.2 ⟨⟨a, fun i => d ∅ a (m.tower_top _) (supportEqUpdate η i) fun _ => False.elim⟩, rfl⟩, u⟩

end ProjectiveVarieties.K
