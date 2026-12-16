module
public import P.WittLinearExtension.ProjectiveLineCones.Bound
public import P.WittLinearExtension.ProjectiveLineCones.GamSubmoduleZMod
public import P.WittLinearExtension.ProjectiveLineCones.MatrixNonneg
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.ResidueGeometry.FiltrationSystems.MeasurePrimeLeMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ArtinLSeries.ProjectiveLineCones

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier}
theorem spanRangeGam_3 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam)
    {a : FinSignTypeAttributeData r} (ha : MeasurableConditionCondition 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : SpecAlgebraicClosureCarrier) :
    L2Filtration.PairingsCancelOnSteps (S.spanRange_6 (gam U) lam ι 0 (r + 1)) (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) (coneRev S 1 a (submoduleZMod_53 ι r) w) := by
  have hopImpl := (S.wittVectorLow_2 (ι := ι) hok 0 (r + 1)).1
  have h1 := ArtinLSeries.RevBijectivePiFinTwoEquivTheory.matrixNonneg_28 S (ι := ι) hok ha haU w
  have h2 := ArtinLSeries.RevBijectivePiFinTwoEquivTheory.matrixNonneg_14 S (ι := ι) hok ha haU w
  have h3 := hopImpl.matrixNonpos (coneRev S 1 a (submoduleZMod_53 ι r) w)
  refine L2Filtration.PairingsCancelOnSteps.symm ?_
  rw [hopImpl.sEqStep]
  change 0 ≤ conePairing (coneRev S 1 a (submoduleZMod_53 ι r) w) _ at h1 h2
  linarith

theorem spanRangeGam_2 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam)
    {y : W.M.F} (hy : (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).subalgebraMvPolynomial W y) :
    L2Filtration.PairingsCancelOnSteps (S.spanRange_6 (gam U) lam ι 0 (r + 1)) (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) y := by
  obtain ⟨ihInProof_2, hN, hL⟩ := S.wittVectorLow_2 (ι := ι) hok 0 (r + 1)
  have hIntermediateFieldMembership : RenamingDisjointCondition (coordIndices (p ^ (0 + 1)) ι (r + 1)) (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) :=
    IioEqRangeMapValEmbeddingUnivTheory.rangeImageWittVector S hok.pf le_rfl
  have integerInProof_16 : IsPolarToInvariants (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) := by
    rw [IioEqRangeMapValEmbeddingUnivTheory.wittVectorEqSpan S hok.pf]
    exact (IioEqRangeMapValEmbeddingUnivTheory.matrixConditionSpan_2 (fun l => IioEqRangeMapValEmbeddingUnivTheory.coneInProof_11 S hok.pf (IioEqRangeMapValEmbeddingUnivTheory.submoduleZModSubmoduleSubfield l)) (r + 1)).1
  exact (matrixIdentity_58 (LevelLift.evalIffSmul_4 ihInProof_2) ⟨hN, LevelLift.subringIff.2 hL⟩ ⟨integerInProof_16, LevelLift.subringIff.2 hIntermediateFieldMembership⟩ hy).1

end ArtinLSeries.ProjectiveLineCones.IsDenseOnePointTheory
