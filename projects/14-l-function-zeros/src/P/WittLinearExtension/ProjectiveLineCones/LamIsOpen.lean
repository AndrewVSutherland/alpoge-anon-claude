module
public import P.WittLinearExtension.ProjectiveLineCones.MvPolynomialEqAeval
public import P.WittLinearExtension.ProjectiveLineCones.ToNNRealGt
public import P.WittLinearExtension.ProjectiveLineCones.SpanRangeGam
public import P.WittLinearExtension.ProjectiveLineCones.LamLow
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueGeometry.FiltrationSystems.ElimInr
public import P.ResidueGeometry.FiltrationSystems.MeasurePrimeLeMatrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

namespace DependsOnIsLtTheory

theorem dependsOnInProof_12 : DependsOn (dNotMemAdjoin (p := p) ι r) ((coordIndices (p ^ (0 + 1)) ι (r + 1) : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
  intro ω ω' h
  funext l
  exact dependsOnSubmoduleSubfield (p := p) (m := 0) (ι := ι) (l := (l : ℕ))
    (I := coordIndices (p ^ (0 + 1)) ι (r + 1)) (Finset.mem_image.2 ⟨l, Finset.mem_range.2 l.isLt, rfl⟩) h

theorem rangeImageLam (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam) (v : SpecAlgebraicClosureCarrier) :
    RenamingDisjointCondition (coordIndices (p ^ (0 + 1)) ι (r + 1)) (mvPolynomialEqAeval S U lam ι r v) := by
  have h1 : RenamingDisjointCondition (coordIndices (p ^ (0 + 1)) ι (r + 1)) (coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) v) :=
    IsFixedByStabilizer.renamingZIdentity (submoduleMatrix_22 S (coneGam hW hUo hUI) subgroupZModFinrankIdentity v) dependsOnInProof_12
  have h2 := (S.wittVectorLow_2 (ι := ι) hok 0 (r + 1)).2.2
  exact (isClosedInProof _).1.box _ h1 _ ((isClosedInProof _).1.smul _ _ h2)

theorem matrixConditionLam (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam) (v : SpecAlgebraicClosureCarrier) :
    IsPolarToInvariants (mvPolynomialEqAeval S U lam ι r v) := by
  obtain ⟨ihInProof_2, hN, hL⟩ := S.wittVectorLow_2 (ι := ι) hok 0 (r + 1)
  have hIntermediateFieldMembership : RenamingDisjointCondition (coordIndices (p ^ (0 + 1)) ι (r + 1)) (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) :=
    IioEqRangeMapValEmbeddingUnivTheory.rangeImageWittVector S hok.pf le_rfl
  have integerInProof_16 : IsPolarToInvariants (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) := by
    rw [IioEqRangeMapValEmbeddingUnivTheory.wittVectorEqSpan S hok.pf]
    exact (IioEqRangeMapValEmbeddingUnivTheory.matrixConditionSpan_2 (fun l => IioEqRangeMapValEmbeddingUnivTheory.coneInProof_11 S hok.pf (IioEqRangeMapValEmbeddingUnivTheory.submoduleZModSubmoduleSubfield l)) (r + 1)).1
  exact (matrixCondition_5 (LevelLift.evalIffSmul_4 ihInProof_2) ⟨hN, ⟨_, hL⟩⟩ ⟨integerInProof_16, ⟨_, hIntermediateFieldMembership⟩⟩
    (matrixCondition_10 S (coneGam hW hUo hUI) subgroupZModFinrankIdentity v) (spanRangeGam S hW hUo hUI hok v) _).1

end DependsOnIsLtTheory

open DependsOnIsLtTheory in
theorem lamInProof_4 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam)
    {u v : SpecAlgebraicClosureCarrier} (huv : SpecAlgebraicClosureCarrier.idealInclusion p u ≠ SpecAlgebraicClosureCarrier.idealInclusion p v) {y : W.M.F}
    (hy : (FamElimInrDepNilData.cardLeMul (coordIndices (p ^ (0 + 1)) ι (r + 1))).subalgebraMvPolynomial W y) :
    L2Filtration.PairingsCancelOnSteps (mvPolynomialEqAeval S U lam ι r u) (mvPolynomialEqAeval S U lam ι r v) y :=
  (matrixIdentity_58 (lamInProof_31 S hW hUo hUI hok huv)
    ⟨matrixConditionLam S hW hUo hUI hok u, LevelLift.subringIff.2 (rangeImageLam S hW hUo hUI hok u)⟩
    ⟨matrixConditionLam S hW hUo hUI hok v, LevelLift.subringIff.2 (rangeImageLam S hW hUo hUI hok v)⟩ hy).1

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
