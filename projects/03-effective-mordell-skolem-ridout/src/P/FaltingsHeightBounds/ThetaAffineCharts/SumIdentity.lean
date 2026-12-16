module

public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

private theorem sumIdentity_774 {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {n : ℕ} (a J : Fin n → K) (w : Fin n → W) (ω : W)
    (hw : ∀ k, w k = J k • ω) (hsum : ∑ k, a k * J k = 1) : ω = ∑ k, a k • w k := by
  simp_rw [hw, smul_smul, ← Finset.sum_smul, hsum, one_smul]

theorem sumIdentity_186 : ArithmeticAbelianHeightsCondition_71 := by
  intro reflInProof_14 g
  obtain ⟨M₀, hOneBound_23, h⟩ := reflInProof_14 g
  refine ⟨M₀, hOneBound_23, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm b => ?_⟩
  obtain ⟨n, a, J, I, hk, hsum⟩ := h M hM hdvd τ hτ L i y hy F ρ hρ m hm b
  exact ⟨n, a, I, fun k => (hk k).1,
    sumIdentity_774 a J _ _ (fun k => (hk k).2.2) hsum⟩

end Arithmetic.AbelianHeights
