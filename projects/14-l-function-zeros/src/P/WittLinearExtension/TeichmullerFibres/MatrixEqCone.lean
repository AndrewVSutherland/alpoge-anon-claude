module
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.WittLinearExtension.TeichmullerFibres.UnivIdentity
public import P.WittLinearExtension.TeichmullerFibres.LamGamCondition
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.TrueImpliesFunextIffTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction Matrix ArtinLSeries.WittLinearExtension

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)

theorem matrixEqCone_4 {σ Δ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (A α)) {E : MixedSampleSpace → σ → ZMod (p ^ n)} (hE : IsUniformLocal E) {Y : MixedSampleSpace → Δ} (hY : Indep E Y) :
    conePairing (entropyFiltration W (pairVariables E Y)) (ZeroFreeHalfPlane.Cone.lNeCard S n A E) = ∑ α, ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (A α) := by
  have hEImpl := (iffCardSubmoduleIndep (E := fun α ω => E ω α)).1 hE
  have key := matrixConditionEqDist (Z := fun α ω => E ω α) (Z' := Y) hEImpl.2 hY
    (fun α => (S.coneMatrixCondition (hEImpl.1 α)).1.coneGen) (fun α x hx => (S.coneMatrixCondition (hEImpl.1 α)).2 x hx)
    (x := fun α => entropyFiltration W fun ω => E ω α) (x' := fun α => ZeroFreeHalfPlane.spanRange S n (A α) fun ω => E ω α)
    (fun α => Cone.gen (Or.inr (Or.inr rfl))) (fun α => ZeroFreeHalfPlane.Cone.coneSpanRange S (hA α))
    (submoduleMatrix_3 hY.2.1) ((submoduleMatrixIsClosed Y).1.zero)
  have logHeightInProof_10 : entropyFiltration W E = boxSum Finset.univ fun α => entropyFiltration W fun ω => E ω α :=
    spanIdentity_18 (e := fun α ω => E ω α) hE Finset.univ fun ω ω' => by
      simp only [Finset.mem_univ, true_implies]
      exact funext_iff
  have hsum := key.2.2.1
  rw [boxEqTop, matrixEqZero, add_zero] at hsum
  rw [(entropyFiltration_pair_and_orthogonal_of_indep hY).1, logHeightInProof_10, ZeroFreeHalfPlane.Cone.lNeCard, hsum]
  exact Finset.sum_congr rfl fun α _ => ZeroFreeHalfPlane.Cone.matrixIdentity_119 S (hA α) (hEImpl.1 α)

end ArtinLSeries.ProjectiveLineCones.TrueImpliesFunextIffTheory
