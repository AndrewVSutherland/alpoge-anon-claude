module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.ToEmbeddingMeanTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem famGtMatrix_2 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ φ, w.AtTopMeasureCondition sc q (a φ)) :
    CondSuccCondition (famBox_5 r (FamImpl.productSubmodules fun φ => (J φ).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (ShiftedCoefficientFamilies.famZMod (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1) 0 := by
  classical
  intro X hX
  set V : σ × Fin (r + 1) → MixedSampleSpace → ZMod q := fun α o => X o α
  obtain ⟨hV, overIndep_2⟩ := iffCardSubmoduleIndep.1 (show IsUniformLocal fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := matrixConditionMembership overIndep_2 (x := fun α => (J α.1).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (V α))
    (fun α => ⟨matrixCondition_4 w.A.prod ((J α.1).toNeZeroSubmoduleZModDigitsData.toFamImpl.mean _ (hV α)), (J α.1).toNeZeroSubmoduleZModDigitsData.toFamImpl.fix _ (hV α)⟩)
  have e : (famBox_5 r (FamImpl.productSubmodules fun φ => (J φ).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X =
      (ShiftedCoefficientFamilies.famZMod (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1).Y X := by
    show (boxSum Finset.univ fun l : Fin (r + 1) => ((r - (l : ℕ) : ℕ) : ℝ≥0) •
        boxSum Finset.univ fun φ : σ => (J φ).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (V (φ, l))) =
      boxSum Finset.univ fun α : σ × Fin (r + 1) =>
        (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0) • (J α.1).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (V α)
    simp only [add_zero]
    have hu : ∀ α : σ × Fin (r + 1), ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) • (J α.1).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (V α) ∈ 𝒦 :=
      fun α => hK.smul _ _ (hmem α)
    rw [hK.spanIdentity_19 (Equiv.prodComm (Fin (r + 1)) σ).toEmbedding hu
      (fun α hα => absurd ⟨(Equiv.prodComm (Fin (r + 1)) σ).symm α,
        (Equiv.prodComm (Fin (r + 1)) σ).apply_symm_apply α⟩ hα),
]
    refine Eq.symm ((hK.spanIdentity_15 (τ := σ)
      (w := fun p : Fin (r + 1) × σ => ((r - (p.1 : ℕ) : ℕ) : ℝ≥0) • (J p.2).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (V (p.2, p.1)))
      (fun p => hu (p.2, p.1))).trans ?_)
    congr 1
    funext l
    exact (ArithmeticProofFramework.ResidueGeometry.spanIdentity_3 ((r - (l : ℕ) : ℕ) : ℝ≥0) Finset.univ
      fun φ : σ => (J φ).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y (V (φ, l))).symm
  rw [e, dist_self]

end ArtinLSeries.RampProfiles.ToEmbeddingMeanTheory
