module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SqrtMulBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem oneBound_71 {β : ℝ} {r : ℕ} (l : Fin (artinLSeriesCutOutInWeight β r + 1)) : artinLSeriesCutOutInWeight_4 β r l ≤ 1 := by
  unfold artinLSeriesCutOutInWeight_4
  have hle : artinLSeriesCutOutInWeight β r - (l : ℕ) + r ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
  rcases Nat.eq_zero_or_pos (artinLSeriesCutOutInWeight_2 β r) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hle

theorem zModValuationSubring {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q] [NeZero q]
    {ξ : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => Q)} {y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : Le zMod_2 ξ y δ) :
    Le zMod_2 (valuationSubringInProof_9 (β := β) ξ) (valuationSubringInProof_9 (β := β) y) (δ * Real.sqrt (artinLSeriesCutOutInWeight β r + 1)) := by
  have hl : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1), Le zMod_2 (ξ.smul (artinLSeriesCutOutInWeight_4 β r l)) (y.smul (artinLSeriesCutOutInWeight_4 β r l)) δ := by
    intro l
    refine FamilyOperations.actInProof (FamilyOperations.actSmul h _) ?_
    have h1 : ((artinLSeriesCutOutInWeight_4 β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast oneBound_71 l
    have h0 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight_4 β r l := (artinLSeriesCutOutInWeight_4 β r l).2
    nlinarith
  have hc := FamilyOperations.actGt_3 (FamilyOperations.actGt (FamilyOperations.actGt_2 hl) (FamilyOperations.uniqueApplySymmApply (boxInProof_16 (Φ := Φ) (β := β) (r := r) q)))
    (boxInProof_16 (Φ := Φ) (β := β) (r := r) Q)
  refine FamilyOperations.actInProof hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf


end ArtinLSeries.CutOutInWeightImpl.SqrtMulBoxTheory
