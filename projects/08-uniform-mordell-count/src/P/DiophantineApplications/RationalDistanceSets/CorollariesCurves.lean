module
public import P.DiophantineApplications.RationalDistanceSets.LiftCondition5
public import P.DiophantineApplications.RationalDistanceSets.FractionalIdealIffHeightOne

@[expose] public section

namespace Corollaries.RationalDistanceSets

open IntermediateField

theorem corollariesCurves_14 : CharZeroTranscendentalCondition_22 := by
  intro k K _ _ _ _ t ht _
  obtain ⟨δ, -, hD⟩ := Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory.NumberFieldSupportCondition_3.kaehlerDifferentialIdentity_2 k K t ht
  intro ω
  have hω : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D k K)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  have hle : Submodule.span K (Set.range (KaehlerDifferential.D k K)) ≤
      K ∙ KaehlerDifferential.D k K t := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    rw [hD u]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact Submodule.mem_span_singleton.mp (hle hω)

end Corollaries.RationalDistanceSets
