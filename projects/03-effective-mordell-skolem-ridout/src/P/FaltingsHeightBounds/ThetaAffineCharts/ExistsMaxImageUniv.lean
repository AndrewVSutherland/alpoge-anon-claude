module
public import P.FaltingsHeightBounds.ThetaAffineCharts.CoordBlowupChartRing

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem existsMaxImageUniv_3 : TopFormModelCondition_2 := by
  intro hNeInProof g M hM τ hτ L _ i F _ _ ρ hρ O
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ
    (fun c => O.valuation (expInProof_10 hM ρ c)) ⟨arithmeticAbelianHeights_5 hM, Finset.mem_univ _⟩
  refine ⟨b, fun c => ?_⟩
  have h0 : expInProof_10 hM ρ b ≠ 0 := hNeInProof g M hM τ hτ L i F ρ hρ b
  have hpos : 0 < O.valuation (expInProof_10 hM ρ b) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h0)
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
  exact hb c (Finset.mem_univ c)

end Arithmetic.AbelianHeights
