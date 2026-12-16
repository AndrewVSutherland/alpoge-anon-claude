module
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.Framework.GaussianModelRealization.PartitionPaths.Renaming
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.PiSplitAtProdAssocTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction

theorem addGt_2 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal fun ω => E ω + E' ω := by
  let e : Γ × Γ ≃ Γ × Γ :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h2 : IsUniformLocal (pairVariables (fun ω => E ω + E' ω) E') := submoduleIndep h e
  exact submoduleSubmoduleHA h2

theorem hgLoc {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
    {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E₀ schemeIdealSheafData_4 : MixedSampleSpace → Γ} (h₀ : IsUniformLocal (pairVariables E₀ schemeIdealSheafData_4))
    {δ : ℝ} (hd : dist (x (fun ω => E₀ ω + schemeIdealSheafData_4 ω) ⊞₂ y schemeIdealSheafData_4) (x E₀ ⊞₂ y schemeIdealSheafData_4) ≤ δ) : DistSubmoduleCondition δ x y := by
  intro E E' hE
  obtain ⟨g, hg, hg'⟩ := residualByPowEqDecayLog h₀.1 hE.1 (bothInProof h₀ hE)
  subst hg hg'
  have e1 : x (fun ω => moveVar g E₀ ω + moveVar g schemeIdealSheafData_4 ω) = g • x (fun ω => E₀ ω + schemeIdealSheafData_4 ω) := by
    rw [hx g _ (addGt_2 h₀)]
    rfl
  rw [e1, ← hx g E₀ (submoduleSubmoduleHA h₀), ← hy g schemeIdealSheafData_4 (submoduleHASubmodule h₀)]
  simp only [GaussianGeometry.arithmeticActionLeftMulMatrix, ← GaussianGeometry.subgroupEquivNatAbsEq_2, (W.isometryInProof_2 g).dist_eq]
  exact hd

end ArtinLSeries.FullImpl.PiSplitAtProdAssocTheory
