module

public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ImageInjective

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.IsSaturatedImpl.IsDenseBoxTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem matrixConditionCone_2 (hW : ZeroFreeHalfPlane.IooCondition) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (a α))
    (t : ℝ≥0) {Z : MixedSampleSpace → σ → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) :
    IsPolarToInvariants (ZeroFreeHalfPlane.Cone.lNeCard S n a Z ⊞₂ t • entropyFiltration W Z) := by
  have hx : IsPolarToInvariants (ZeroFreeHalfPlane.Cone.lNeCard S n a Z) := (ZeroFreeHalfPlane.Cone.spanIdentityEqv S ha).2 Z hZImpl
  have hf : IsFixedByStabilizer Z (ZeroFreeHalfPlane.Cone.lNeCard S n a Z) := ZeroFreeHalfPlane.Cone.submoduleMatrix_15 S ha hZImpl
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RadialMetricAction.valueEqZero_3, boxEqTop]
    exact hx
  · have hd := SupportSingleSubsetIsDenseTheory.indRangeIdentity (W := W) hZImpl ⟨hx.smul t⁻¹, (submoduleMatrixIsClosed Z).1.smul t⁻¹ _ hf⟩
    have h := hd.box.smul t
    rwa [boxIdentity, smul_smul, mul_inv_cancel₀ ht, one_smul] at h

end ArtinLSeries.IsSaturatedImpl.IsDenseBoxTheory
