module
public import P.WittLinearExtension.ProjectiveLineCones.MvPolynomialEqAeval
public import P.WittLinearExtension.ProjectiveLineCones.ToNNRealGt
public import P.WittLinearExtension.ProjectiveLineCones.SpanRangeGam
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.ProjectiveLineCones.ConeGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem coneEqSubmodule_2 (γ : ℝ → ℝ≥0) : coneInProof_6 r 1 γ + coneInProof_6 r 1 γ ∘ Fin.rev = submoduleInProof_86 r 1 γ := by
  funext i j μ
  have hi := i.isLt
  simp only [coneInProof_6, submoduleInProof_86, Pi.add_apply, Function.comp_apply, Pi.smul_apply, Fin.val_rev]
  rw [← add_nsmul]
  congr 1
  omega

theorem lamInProof_31 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam) {u v : SpecAlgebraicClosureCarrier} (huv : SpecAlgebraicClosureCarrier.idealInclusion p u ≠ SpecAlgebraicClosureCarrier.idealInclusion p v) :
    L2Filtration.IsOpposite (mvPolynomialEqAeval S U lam ι r u) (mvPolynomialEqAeval S U lam ι r v) := by
  have hopImpl : L2Filtration.IsOpposite (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) (S.spanRange_6 (gam U) lam ι 0 (r + 1)) :=
    (S.wittVectorLow_2 hok 0 (r + 1)).1
  have powEqMul := spanRangeGam S (r := r) (ι := ι) hW hUo hUI hok u
  have powEqMul_2 := spanRangeGam S (r := r) (ι := ι) hW hUo hUI hok v
  have hsum : coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) v ⊞₂ coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) u =
      (r : ℝ≥0) • S.wittVector_4 (gam U) ι (low p 0 (r + 1)) := by
    obtain ⟨C, hC, e⟩ := ArtinLSeries.ProjectiveLineCones.isUnitEqCone S (coneGam hW hUo hUI) (coneGam hW hUo hUI)
      coneGam_4.1 coneGam_4.1 subgroupZModFinrankIdentity huv
    rw [e, coneEqSubmodule_2]
    exact IUnionSingletonEqRangeLsingleApplyTheory.coneGt_2 S hW hUo hUI hok hC
  unfold L2Filtration.IsOpposite mvPolynomialEqAeval
  set N := S.spanRange_6 (gam U) lam ι 0 (r + 1) with hN
  set Z := S.wittVector_4 (gam U) ι (low p 0 (r + 1)) with hZImpl
  set A := coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) u with hA
  set B := coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) v with hB
  set t : ℝ≥0 := (r : ℝ≥0) / 2 with ht
  have h' : L2Filtration.IsOpposite (t • N) (t • Z) := hopImpl.symm.smul t
  have hTsubTsubEqMin : L2Filtration.PairingsCancelOnSteps (t • N) (t • Z) A := L2Filtration.IsOpposite.smulStepCondition hopImpl.symm powEqMul t
  have commRingCatOfHom : L2Filtration.PairingsCancelOnSteps (t • N) (t • Z) B := L2Filtration.IsOpposite.smulStepCondition hopImpl.symm powEqMul_2 t
  have hDelIdentity : L2Filtration.PairingsCancelOnSteps (t • N) (t • Z) (t • N) := L2Filtration.IsOpposite.constSmul h'
  calc A ⊞₂ t • N ⊞₂ (B ⊞₂ t • N) = A ⊞₂ t • N ⊞₂ B ⊞₂ t • N :=
        (L2Filtration.IsOpposite.elimShiftEq h' (L2Filtration.IsOpposite.stepInProof h' hTsubTsubEqMin hDelIdentity) commRingCatOfHom).symm
    _ = B ⊞₂ A ⊞₂ t • N ⊞₂ t • N := by
        rw [RadialMetricAction.boxMidIdentityEq (A ⊞₂ t • N) B, ← L2Filtration.IsOpposite.elimShiftEq h' commRingCatOfHom hTsubTsubEqMin]
    _ = B ⊞₂ A ⊞₂ (t • N ⊞₂ t • N) := L2Filtration.IsOpposite.elimShiftEq h' (L2Filtration.IsOpposite.stepInProof h' commRingCatOfHom hTsubTsubEqMin) hDelIdentity
    _ = (r : ℝ≥0) • Z ⊞₂ (r : ℝ≥0) • N := by
        rw [hsum, RadialMetricAction.addIdentity_5, ht, add_halves]
    _ = 0 := by
        rw [← RadialMetricAction.boxIdentity, show Z ⊞₂ N = 0 from hopImpl, RadialMetricAction.valueEqZero_10]

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
