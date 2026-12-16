module

public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.GaloisReductionEstimates.EquivariantFamilies.ComapSubmodule
public import P.BoxTileEstimates.ModulusFrames.InjEqPropext
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.NeZeroMeanTheory.FoldrToListTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

variable {w : PairMemDomUpperData}

theorem spanIdentity_3 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • boxSum s x = boxSum s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact RadialMetricAction.valueEqZero_10 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [RadialMetricAction.boxIdentity, ih]

end ArtinLSeries.NeZeroMeanTheory.FoldrToListTheory_2

namespace ArtinLSeries.NeZeroMeanTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

variable {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' submoduleInProof_35 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (submoduleInProof_35 α)]

theorem spanIdentity_107 (X₁ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (E : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (submoduleInProof_35 k.1))
    (hU : IsUniformLocal (fun ω k => (X₁ k ω, E k ω))) (ρ : ℝ≥0) :
    ρ • w.spanUniv_15 ch X₁ E = boxSum Finset.univ fun k : σ × Fin N =>
      if k.1 ∈ ch then ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)) else (0 : w.A.M.F) := by
  have overIndep_2 : MutuallyIndependent (fun k : σ × Fin N => pairVariables (X₁ k) (E k)) :=
    (iffCardSubmoduleIndep (E := fun k ω => (X₁ k ω, E k ω)).1 hU).2
  have hL : ∀ k, Loc (pairVariables (X₁ k) (E k)) := overIndep_2.1
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) overIndep_2
    (x := fun k => entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k))) fun k => ⟨matrixCondition (hL k), submoduleMatrix_3 (hL k)⟩
  unfold PairMemDomUpperData.spanUniv_15
  rw [FoldrToListTheory_2.spanIdentity_3,
    AddLeftCancelDivLtDivOfLtOfDvdTheory.spanIdentity_63 spanInProof_19 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => spanInProof_19.smul ρ _ (hmem k)]

end ArtinLSeries.NeZeroMeanTheory
