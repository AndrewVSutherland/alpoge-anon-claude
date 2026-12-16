module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

private theorem renameInl_6 {g M k : ℕ}
    {G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : CharZeroDerivationRankGermData g M → CharZeroDerivationRankGermData g M ⊕ Frame g M)
      G).IsWeightedHomogeneous (frameInProof_22 g M) k := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  have h := hG hu
  simp only [Finsupp.weight_apply, Pi.one_apply] at h
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • frameInProof_22 g M i)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  simpa [frameInProof_22] using h

private theorem aevalEqEval_54 {g M : ℕ} (G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ)
    (u : CharZeroDerivationRankGermData g M → ℂ) (v : Frame g M → ℂ) :
    aeval (Sum.elim u v) (rename Sum.inl G) = eval u G := by
  rw [aeval_rename]
  rfl

theorem keyRename_3 : ArithmeticAbelianHeightsCondition_318 := by
  intro hV g M hM hM0Impl L hL
  obtain ⟨ρ, hρ⟩ := hV g M hM hM0Impl L hL
  refine ⟨ρ, fun k G hk hG hF τ hτ => ?_⟩
  have key := hρ k (rename Sum.inl G) hk (renameInl_6 hG) (fun σ ζ hζ => by
    obtain ⟨a, ha, hs⟩ := hF σ ζ hζ
    exact ⟨a, ha, fun τ hτ => by rw [aevalEqEval_54]; exact hs τ hτ⟩) τ hτ
  rwa [frameInProof_23, aevalEqEval_54] at key

end Arithmetic.AbelianHeights
