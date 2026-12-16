module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LocalResolutionDataIndex
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisSqrtTheory.CoeToNNRealSumMapToListTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem icoLeSqrt (E : LocalResolutionData L) {r q : ℕ} [NeZero q] (σ : ℕ → ℝ) {s : ℝ} (algebraMapInProof_146 : ∀ j, 0 ≤ σ j)
    (hσ : ∀ j, σ j ≤ s) (X : MixedSampleSpace → expIdentity E.w.D q) (hX : IsUniformLocal X) :
    radius (E.icoInProof σ r X) ≤ r * s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
  have hs0 : 0 ≤ s := (algebraMapInProof_146 0).trans (hσ 0)
  have hF : ∀ j : ℕ, radius (entropyFiltration E.w.W (E.finrankBound (j + 1) X)) ≤ Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    have hfunImpl : IsDeterminedBy (E.finrankBound (j + 1) X) X := by
      intro ω ω' h
      have e1 : E.finrankBound (j + 1) X ω = E.finrankBound (j + 1) (fun _ => X ω) ω := rfl
      have e2 : E.finrankBound (j + 1) X ω' = E.finrankBound (j + 1) (fun _ => X ω') ω := rfl
      rw [e1, e2, h]
    have hsq : radius (entropyFiltration E.w.W (E.finrankBound (j + 1) X)) ^ 2 ≤ Fintype.card E.w.D * Real.log q := by
      rw [radius_sq_entropyFiltration_eq_entropy (hX.1.rootSharpMordellConjecture hfunImpl)]
      refine (logIdentityCardBoundLe hX.1 hfunImpl).trans_eq ?_
      rw [hX.H, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  have hw : ∀ j : ℕ, (((σ j - σ (j + 1)).toNNReal : ℝ≥0) : ℝ) ≤ s := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (by linarith [hσ j, algebraMapInProof_146 (j + 1)]) hs0
  have prodMulDistribHprod : ∀ (l : List ℕ) (u : ℕ → E.w.W.M.F),
      radius ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun j => radius (u j)).sum := by
    intro l u
    induction l with
    | nil => simp [radius]
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (ENNRealIsDenseTheory.spanLeCard _ _).trans (add_le_add le_rfl ih)
  have htermImpl : ∀ j : ℕ, radius ((σ j - σ (j + 1)).toNNReal • entropyFiltration E.w.W (E.finrankBound (j + 1) X)) ≤
      s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    rw [valuationIdentity_3]
    exact mul_le_mul (hw j) (hF j) dist_nonneg hs0
  unfold LocalResolutionData.icoInProof boxSum
  refine (prodMulDistribHprod _ _).trans ?_
  rw [Finset.sum_map_toList (s := Finset.range r) (f := fun j => radius ((σ j - σ (j + 1)).toNNReal •
    entropyFiltration E.w.W (E.finrankBound (j + 1) X)))]
  refine (Finset.sum_le_sum fun j _ => htermImpl j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

end ArtinLSeries.IsGaloisSqrtTheory.CoeToNNRealSumMapToListTheory

end
