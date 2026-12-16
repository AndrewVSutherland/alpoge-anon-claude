module
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.BoxTileEstimates.ModulusFrames.SubmoduleIdentity2
public import P.BoxTileEstimates.ModulusFrames.SubmoduleIdentity3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem submoduleIdentity_120 (hH : NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (ch : Finset σ) (q' submoduleInProof_35 : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (submoduleInProof_35 α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, submoduleInProof_35 α = univFilter_6 Q A α) →
      (∀ α ∈ ch, (submoduleInProof_35 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (E : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (submoduleInProof_35 k.1))
      (X' : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q' k.1)), IsUniformLocal (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.rootInProof_3 (Q j) (w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X'))
          (w.fderivBound N (expInProof_25 sc g) Ω (Q j) (A j) (submoduleZMod_41 ch X₁ E X')) -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 ≤
      w.rootInProof_3 (Q j) (w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X'))
        ((expInProof_25 sc g).toNNReal • w.spanUniv_15 ch X₁ E) := by
  obtain ⟨c1, h1⟩ := submoduleIdentity_118 hH
  obtain ⟨c2, h2⟩ := submoduleIdentity_150 hH
  refine ⟨max c1 c2, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' submoduleInProof_35 _ _ m Q A hQ hLogLePow_11 hA hNBound_4 hLogBound_45 X₁ E X' hU j
  have e1 := h1 c' (le_trans (le_max_left _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' submoduleInProof_35 m Q A hQ hLogLePow_11 hA
    hNBound_4 hLogBound_45 X₁ E X' hU j
  have e2 := h2 c' (le_trans (le_max_right _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' submoduleInProof_35 m Q A hQ hLogLePow_11 hA
    hNBound_4 hLogBound_45 X₁ E X' hU j
  have hsplit : ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by ring
  rw [hsplit]
  linarith

end ArtinLSeries
