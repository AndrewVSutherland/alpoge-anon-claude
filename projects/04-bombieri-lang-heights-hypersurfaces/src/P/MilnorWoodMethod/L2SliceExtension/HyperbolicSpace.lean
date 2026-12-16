import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

theorem hyperbolicSpace : ArithmeticCondition_540 := by
  intro subInProof_19 n X _ U _ C a hp
  have hptImpl : ∀ (x : U.Ω) (η : Hyperbolic.Space n), C.p x = supIdentity a η →
      (x : X) ∈ (U.slice a).Ω ∧ (U.slice a).p (x : X) = η := by
    intro x η hx
    have h : U.p (x : X) = supIdentity a η := by rw [← hp]; exact hx
    refine ⟨⟨x.2, ?_⟩, ?_⟩
    · rw [h]; simp [supIdentity]
    · show Fin.tail (U.p (x : X)) = η
      rw [h]; simp [supIdentity]
  refine ⟨fun f hf O σ hσ => ?_, fun g g' hg => ?_⟩
  · obtain ⟨hO, -, hc, hLine_6⟩ := hσ
    have he : Continuous (supIdentity a) := ((subInProof_19 n a).2.1).continuous
    have hs : (U.slice a).IsOpenDifferentiableOnCondition (supIdentity a ⁻¹' O) (fun η => (σ (supIdentity a η) : X)) := by
      refine ⟨hO.preimage he, ?_, fun η hη => hptImpl _ η (hLine_6 _ hη)⟩
      exact continuous_subtype_val.comp_continuousOn
        (hc.comp he.continuousOn (fun η hη => hη))
    exact hf _ _ hs
  · unfold MvPolynomialSubmoduleSubgroupData.supIdentity_6 SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
    refine MeasureTheory.lintegral_mono fun η => ?_
    have hmem : ∀ x : C.p ⁻¹' {supIdentity a η}, ((x : U.Ω) : X) ∈ (U.slice a).detLogIff η := by
      intro x
      obtain ⟨h1, h2⟩ := hptImpl (x : U.Ω) η x.2
      exact ⟨h1, h2⟩
    let i : C.p ⁻¹' {supIdentity a η} → (U.slice a).detLogIff η := fun x => ⟨((x : U.Ω) : X), hmem x⟩
    have hi : Function.Injective i := by
      intro x y hxy
      simp only [i, Subtype.mk.injEq] at hxy
      exact Subtype.ext (Subtype.ext hxy)
    calc ∑' x : C.p ⁻¹' {supIdentity a η}, g x
        ≤ ∑' x : C.p ⁻¹' {supIdentity a η}, g' (i x : X) := ENNReal.tsum_le_tsum fun x => hg x
      _ ≤ ∑' y : (U.slice a).detLogIff η, g' y :=
          ENNReal.tsum_comp_le_tsum_of_injective hi (fun y : (U.slice a).detLogIff η => g' y)

end Arithmetic.MilnorWood.L2Extension
