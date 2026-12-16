module

public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

theorem insertIdentity_2 {K : Type} [Field K] [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    [DecidableEq (OnePoint K)] {W : GaussianGeometry K} [W.IsDense] (N : Finset (OnePoint K)) (z : OnePoint K → OneCoordFiltration W.M) {w : OnePoint K}
    (hw : w ∉ N) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : MixedSampleSpace → Γ₁} {R : MixedSampleSpace → Γ} {Z₀ : MixedSampleSpace → Θ} (hT : Loc T) (hR : IsUniformLocal R)
    (hi : Indep Z₀ R) (hfix : ∀ v ∈ N, IsFixedByStabilizer Z₀ (z v)) (updateInProof_20 : IsDeterminedBy T Z₀) (t : ℝ≥0) (s : OnePoint K) :
    radius (frobeniusLimit p (insert w N) (Function.update z w (t • entropyFiltration W T ⊞₂ t • entropyFiltration W R)) s) ^ 2 =
      radius (frobeniusLimit p (insert w N) (Function.update z w (t • entropyFiltration W T)) s) ^ 2 + (t : ℝ) ^ 2 * H R := by
  obtain ⟨B, integerInProof_17, hByIdentity_3⟩ := IsUniformLocal.rangeIdentity hR hi.symm
  have ihInProof_2 : L2Filtration.IsOpposite (B.top W) (B.existsCharZeroIsAlgClosed W) := by
    show B.top W ⊞₂ B.existsCharZeroIsAlgClosed W = 0
    rw [boxMidIdentityEq]
    exact LevelLift.topEqZero B
  have hnN : IsPolarToInvariants (B.top W) ∧ B.subringInProof_3 (B.top W) := ⟨(FamElimInrDepNilData.topInProof_2 (W := W) B).1, (FamElimInrDepNilData.subringTop (W := W) B).1⟩
  have hMatrixConditionEqTop_3 : IsPolarToInvariants (B.existsCharZeroIsAlgClosed W) ∧ B.subringInProof_3 (B.existsCharZeroIsAlgClosed W) := ⟨(FamElimInrDepNilData.topInProof_2 (W := W) B).2, (FamElimInrDepNilData.subringTop (W := W) B).2⟩
  have hnR : B.top W = entropyFiltration W R := integerInProof_17.top
  have hoff : ∀ y : W.M.F, IsFixedByStabilizer Z₀ y →
      L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) y ∧ conePairing (B.top W) y = 0 ∧ conePairing (B.existsCharZeroIsAlgClosed W) y = 0 :=
    fun y hy => matrixIdentity_58 ihInProof_2 hnN hMatrixConditionEqTop_3 (IsFixedByStabilizer.existsMvPolynomialAeval hy hByIdentity_3)
  have hSubmoduleMatrixEqSmul_3 : IsFixedByStabilizer Z₀ (t • entropyFiltration W T) := (submoduleMatrixIsClosed Z₀).1.smul t _ ((submoduleMatrix_3 (W := W) hT).mono updateInProof_20)
  have hSubmoduleMatrixEqBy_4 : ∀ v ∈ insert w N, IsFixedByStabilizer Z₀ (Function.update z w (t • entropyFiltration W T) v) := by
    intro v hvImpl
    rcases eq_or_ne v w with rfl | h
    · simpa using hSubmoduleMatrixEqSmul_3
    · rw [Function.update_of_ne h]
      exact hfix v ((Finset.mem_insert.1 hvImpl).resolve_left h)
  have hk : ∀ v ∈ insert w N, L2Filtration.PairingsCancelOnSteps (B.top W) (B.existsCharZeroIsAlgClosed W) (Function.update z w (t • entropyFiltration W T) v) :=
    fun v hvImpl => (hoff _ (hSubmoduleMatrixEqBy_4 v hvImpl)).1
  have edgeInProof_6 := sumIdentity_6 (p := p) (N := insert w N) (z := Function.update z w (t • entropyFiltration W T)) (s := s) ihInProof_2 hk
    (fun v => if v = w then t else 0)
  have hsum : ∑ v ∈ insert w N, (if v = w then t else 0) = t := by
    rw [Finset.sum_insert hw,
      Finset.sum_eq_zero (fun v hvImpl => ite_eq_right_iff.2 (fun h : v = w => absurd (h ▸ hvImpl) hw))]
    simp
  have hcongrImpl : frobeniusLimit p (insert w N) (Function.update z w (t • entropyFiltration W T ⊞₂ t • entropyFiltration W R)) s =
      frobeniusLimit p (insert w N) (fun v => Function.update z w (t • entropyFiltration W T) v ⊞₂ (if v = w then t else 0) • B.top W) s := by
    apply rangeConditionOnePointEq
    intro v _
    rcases eq_or_ne v w with rfl | h
    · simp [hnR]
    · simp [h]
  have hip : conePairing (frobeniusLimit p (insert w N) (Function.update z w (t • entropyFiltration W T)) s) (B.top W) = 0 := by
    have hK := onePointLab (p := p) (N := insert w N) (z := Function.update z w (t • entropyFiltration W T)) (s := s) ihInProof_2 hk
    have h1 := (ihInProof_2.sEqStep _).1 hK
    have hpos := matrixBound_6 (p := p) (N := insert w N) (z := Function.update z w (t • entropyFiltration W T)) (s := s) (B.top W)
    have injectivePos_2 := matrixBound_6 (p := p) (N := insert w N) (z := Function.update z w (t • entropyFiltration W T)) (s := s) (B.existsCharZeroIsAlgClosed W)
    have e1 : ∑ v ∈ insert w N, conePairing (Function.update z w (t • entropyFiltration W T) v) (B.top W) = 0 :=
      Finset.sum_eq_zero fun v hvImpl => by rw [matrixIdentity]; exact (hoff _ (hSubmoduleMatrixEqBy_4 v hvImpl)).2.1
    have e2 : ∑ v ∈ insert w N, conePairing (Function.update z w (t • entropyFiltration W T) v) (B.existsCharZeroIsAlgClosed W) = 0 :=
      Finset.sum_eq_zero fun v hvImpl => by rw [matrixIdentity]; exact (hoff _ (hSubmoduleMatrixEqBy_4 v hvImpl)).2.2
    linarith
  rw [hcongrImpl, edgeInProof_6, hsum, powEqMatrix, valuationIdentity_3, matrixIdentity_2, hip, mul_pow, hnR, radius_sq_entropyFiltration_eq_entropy hR.1]
  ring

end ZeroFreeHalfPlane
