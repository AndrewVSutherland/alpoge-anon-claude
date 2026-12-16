module
public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.BoxHboundTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.RampProfiles

theorem zModSqrt {w : PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {Q q : ℕ} [NeZero Q] [NeZero q]
    {ξ : FamImpl w (Box fun _ : σ => Q)} {y : FamImpl w (Box fun _ : σ => q)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : Le zMod_2 ξ y (δ * Real.sqrt (Fintype.card σ))) :
    Le zMod_2 (famBox_5 r ξ) (famBox_5 r y) (r * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) := by
  have hs : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  have h1 := FamilyOperations.actGt_2 fun l : Fin (r + 1) => FamilyOperations.actSmul h (((r - (l : ℕ) : ℕ) : ℝ≥0))
  have h2 := FamilyOperations.actGt (FamilyOperations.actGt_3 h1 (zMod_91 σ r Q))
    (FamilyOperations.uniqueApplySymmApply (zMod_91 σ r q))
  refine FamilyOperations.actInProof h2 ?_
  have hbound : ∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2 ≤
      ((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2 := by
    calc ∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2
        ≤ ∑ _l : Fin (r + 1), ((r : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2 := by
          gcongr with l
          exact_mod_cast Nat.sub_le r l
      _ = ((r : ℝ) + 1) * ((r : ℝ) ^ 2 * δ ^ 2 * (Fintype.card σ : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _)]
          push_cast
          ring
      _ = ((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  calc Real.sqrt (∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * (δ * Real.sqrt (Fintype.card σ))) ^ 2)
      ≤ Real.sqrt (((r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1)))) ^ 2) := Real.sqrt_le_sqrt hbound
    _ = (r : ℝ) * δ * Real.sqrt (Fintype.card (σ × Fin (r + 1))) := Real.sqrt_sq (by positivity)

end ArtinLSeries.RampProfiles.BoxHboundTheory
