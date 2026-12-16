module

public import P.FaltingsHeightBounds.HeightConjectureDefs.NumberFieldTopFormModelCondition
public import P.FaltingsHeightBounds.TopFormNormBounds.ArithmeticAbelianHeightsCondition3

noncomputable section

namespace Arithmetic.AbelianHeights

public theorem algebraMapInProof_23 :
    ArithmeticAbelianHeightsCondition_137 := by
  intro hE hH L' K' _ _ _ _ δ l hl F O isDiscreteValuationRingComap_4 hfin hδ hValuationEqBy_7 relfinrankInProof_2 D hDF differentiableOnEqExp x hx
  obtain ⟨K₁, _, _, _, _, O₁, D₁, F₁, withBoundary_2, hPowBound_73, hHcast_3, hHcast_6, hSupportEqBy, hHcast_2, hHcast_4, hLogIdentity_24⟩ :=
    hE L' K' F O isDiscreteValuationRingComap_4 hfin D hDF differentiableOnEqExp
  have hmem : ∀ z : K', algebraMap K' K₁ z ∈ O₁ ↔ z ∈ O := by
    intro z; rw [← withBoundary_2]; exact Iff.rfl
  have hcast : algebraMap K' K₁ (l : K') = (l : K₁) := map_natCast _ _
  have hl₁ : (l : K₁) ∈ O₁ := hcast ▸ (hmem _).2 hValuationEqBy_7
  have hl₁' : (l : K₁)⁻¹ ∉ O₁ := by
    rw [← hcast, ← map_inv₀, hmem]; exact relfinrankInProof_2
  have hx₁ : algebraMap K' K₁ x ≠ 0 := (map_ne_zero _).2 hx
  have h := hH L' K₁ δ l hl F₁ O₁ hHcast_3 hHcast_6 hSupportEqBy (hHcast_2.trans hδ) hl₁ hl₁' D₁ hHcast_4 hLogIdentity_24
    (algebraMap K' K₁ x) hx₁
  rwa [hPowBound_73, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at h

end Arithmetic.AbelianHeights
