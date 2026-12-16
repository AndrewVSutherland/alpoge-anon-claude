module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.GaloisReductionEstimates.RationalBoxSums.UnivCardSmul2
public import P.GaloisReductionEstimates.RationalBoxSums.UnivCardSmul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem actFam {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (u v : FamImpl w Γ)
    (v₁ : FamImpl w Δ) (K : ℝ≥0) {δ₁ δ₂ δ₃ specCommRingCat_9 : ℝ} (h₁ : Le act u (FamImpl.filterLocal K) δ₁)
    (h₂ : Le act v v₁ δ₂) (h₃ : FamilyOperations.submoduleInProof_46 (FamilyOperations.univCard 1 v) ≤ δ₃)
    (h₄ : ∀ X : MixedSampleSpace → Γ, IsUniformLocal X → conePairing (u.Y X) (entropyFiltration w.A.toGaussianGeometry X) - specCommRingCat_9 ≤ conePairing (u.Y X) (v.Y X)) :
    Le act u (FamImpl.smul K v₁)
      (δ₁ + K * δ₂ + 2 * √(2 * K * specCommRingCat_9 + 2 * K * δ₃ * FamilyOperations.submoduleInProof_46 u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  have hA := FamilyOperations.eNNRealBound (FamilyOperations.actSmul h₂ K) h₁
  have hC := FamilyOperations.actUnivCard hA K
  have hR := FamilyOperations.actInProof_2 hC (FixBoxTheory.univCardSmul v₁ K)
  have hL := FamilyOperations.actInProof_3 hR (FixBoxTheory.univCardSmul_2 u v K h₃ h₄)
  exact FamilyOperations.actInProof hL (le_of_eq (by ring))

end ArtinLSeries.Filter
