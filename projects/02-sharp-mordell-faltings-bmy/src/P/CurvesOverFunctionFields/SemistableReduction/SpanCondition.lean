import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem spanCondition_6 : SpanCondition_2 := by
  intro L Ω F _ _ _ _ _ _ t _ C b B S M hB hw γ hγ i
  obtain ⟨π, hπ, hg⟩ := (hw _).1 ⟨i, rfl⟩
  obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hπ
  have e : ∀ f, (M.v i).comap (C.ρ γ).symm.toRingHom (C.ρ γ f) = M.v i f := fun f => by simp
  obtain ⟨j, hj⟩ := (hw ((M.v i).comap (C.ρ γ).symm.toRingHom)).2 ⟨(γ π.1, γ π.2),
    Finset.mem_offDiag.2 ⟨hB γ _ h1, hB γ _ h2, γ.injective.ne h3⟩, fun c => by
      obtain ⟨c, rfl⟩ := γ.surjective c
      have : metricStrictBound C.X.x (γ π.1) (γ π.2) = C.ρ γ (metricStrictBound C.X.x π.1 π.2) := by
        simp only [metricStrictBound, map_div₀, map_sub, C.heightConjectureIffRoot, C.fix]
      rw [this, ← C.heightConjectureIffRoot, ← map_sub, e, e, ← hγ c]
      exact hg c⟩
  exact ⟨j, fun f => by rw [hj, e]⟩

end Arithmetic.FunctionFieldCurves.NodalReduction
