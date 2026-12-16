module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.ThetaAffineCharts.LamMemO
public import P.FaltingsHeightBounds.SmoothPlaceValuations.Submodule2
public import P.FaltingsHeightBounds.NeronModels.NeronSmoothSmooth
public import P.BombieriLangHeights.HeightTransferSites.PlaceSubalgebraHaveIFree

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal ENNReal
open NumberField Neron Module

public theorem boundIsLocalization : ArithmeticAbelianHeightsCondition_19 := by
  intro K₀ hB hG hD hU K _ A m 𝒩 hm h H
  obtain ⟨F, _, _, ψ, hψ, evalEqFderiv, bound⟩ := hB K A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  have loc := neronSmoothSmooth K (𝓞 K) ⊥ A 𝒩
  obtain ⟨B, -⟩ := MatrixPrimesCondition.kaehlerDifferentialIdentity _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have sub : smoothMultipliers K (𝓞 K) (m.algebraMapCoeff K A.functionField) ⊆ 𝒩.multipliersInProof (m.algebraMapCoeff K A.functionField) :=
    fun c hc z => by
      obtain ⟨O, hO, e, hR⟩ := loc z
      rw [e]
      exact placeSubalgebraHaveIFree K _ _ O _ (by rw [finrank_eq_card_basis B, Fintype.card_fin]) hO fun O' hO' le =>
        hc O' hO' fun r => le (hR r)
  have ne := hG K _ F _ ψ hψ _ m evalEqFderiv
  refine ⟨hU _ K _ m _ H (K₀.dualInProof_18 K _ F _ ψ hψ _ m evalEqFderiv) ne sub, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 K) K :=
    { carrier := 𝒩.multipliersInProof (m.algebraMapCoeff K A.functionField)
      zero_mem' := fun z => by rw [map_zero, zero_smul]; exact NumberFieldTopFormModelCondition_2.regularOn_3 _
      add_mem' := fun ha hb z => by rw [map_add, add_smul]; exact NumberFieldTopFormModelCondition_2.regularOn_2 (ha z) (hb z)
      smul_mem' := fun r c hc z => by
        obtain ⟨O, -, e, hR⟩ := loc z
        have := hc z
        rw [Algebra.smul_def, map_mul, mul_smul]
        rw [e] at this ⊢
        exact NumberFieldTopFormModelCondition_2.regularOn (fun _ hx _ hy => O.mul_mem hx hy) (hR r) this }
  obtain ⟨c, hc, c₀⟩ := ne
  exact hD K _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ⟨c, sub hc, c₀⟩) (bound 𝒩 h) st

end Arithmetic.AbelianHeights.SmoothPlaces
