module
public import P.BoxTileEstimates.ModulusFrames.ZModNeZero
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtFrameTheory.CardSubtypeLeCardPiTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

theorem cardBound_137 {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) (ch : Finset σ) (q submoduleInProof_35 : σ → ℕ)
    [∀ α, NeZero (q α)] [∀ α, NeZero (submoduleInProof_35 α)] {z : ℝ} (hz : 0 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (hNBound_4 : ∀ α ∈ ch, submoduleInProof_35 α = univFilter_6 Q A α)
    (hL : ∑ j, Real.log (Q j) ≤ 2 * z) (C : MixedSampleSpace → MatrixDimDimData N ch q submoduleInProof_35) (hC : IsUniformLocal C) :
    ArithmeticProofFramework.ResidueGeometry.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
  have htermImpl : ∀ k : {k : σ × Fin N // k.1 ∈ ch},
      Real.log (((q k.1.1 : ℕ) : ℝ) * ((submoduleInProof_35 k.1.1 : ℕ) : ℝ)) ≤ 3 * z := by
    intro k
    have hq0Impl : ((q k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    have inlInr : ((submoduleInProof_35 k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    rw [Real.log_mul hq0Impl inlInr]
    have hLogBound_38 : Real.log ((submoduleInProof_35 k.1.1 : ℕ) : ℝ) ≤ 2 * z := by
      rw [hNBound_4 _ k.2, univFilter_6, Nat.cast_prod, Real.log_prod]
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hL
        intro j _ _
        exact Real.log_nonneg (by exact_mod_cast (Q j).2.one_lt.le)
      · intro j _
        exact_mod_cast (Q j).2.ne_zero
    linarith [hq k.1.1]
  rw [ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.H hC, Fintype.card_pi]
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_prod, Nat.cast_mul]
  rw [Real.log_prod (fun k _ => mul_ne_zero (by exact_mod_cast NeZero.ne _) (by exact_mod_cast NeZero.ne _))]
  have hcard : (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) ≤ (Fintype.card σ : ℝ) * N := by
    exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (by rw [Fintype.card_prod, Fintype.card_fin]))
  calc ∑ k : {k : σ × Fin N // k.1 ∈ ch}, Real.log (((q k.1.1 : ℕ) : ℝ) * ((submoduleInProof_35 k.1.1 : ℕ) : ℝ))
        ≤ ∑ _k : {k : σ × Fin N // k.1 ∈ ch}, 3 * z := Finset.sum_le_sum fun k _ => htermImpl k
    _ = (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) * (3 * z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ : ℝ) * N * (3 * z) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = 3 * z * ((Fintype.card σ : ℝ) * N) := by ring

end ArtinLSeries.SqrtFrameTheory.CardSubtypeLeCardPiTheory
