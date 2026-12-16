module
public import P.LogMeasureWeights.LatticeResidueCounting.NeZeroSubmoduleZModData
import P.Framework.PrimePowerFiltrations.EquivariantRules.EquivPermSubtype
import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.RationalPointApproximation.BoxShearEstimates.ZModInr
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

open ExportDependsOnTheory Ultralimits.NatCastModDivLtOfLtMulTheory in
theorem submoduleSizeLeSqrt {K : Type} [Field K] (W : GaussianGeometry K) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    radius (entropyFiltration W (submoduleSize (zMod_20 Y N'))) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ∧
      (∀ v : ℤ, radius (entropyFiltration W (submoduleInProof_96 Y N' v)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) ∧
      radius (negCoordinateFiltration W (zMod_20 Y N')) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) := by
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set V : MixedSampleSpace → ZMod Y × ZMod N' × ZMod N' := fun o => (coordVar Y 0 o, coordVar N' 1 o, coordVar N' 2 o) with hV
  have hLocEqInr : Loc V := by
    have h0 := (AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (q := Y) (by omega) 0).1
    have h1 := (AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (q := N') (by omega) 1).1
    have h2 := (AbsSubLeExpectEqSumDivCardTheory.coordInProof_2 (q := N') (by omega) 2).1
    exact h0.evalEqZero (h1.evalEqZero h2)
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hN1 : (1 : ℝ) ≤ N' := by exact_mod_cast (by omega : 1 ≤ N')
  have hHV : H V ≤ 2 * Real.log ((Y : ℝ) * N') := by
    have h := logBound_28 hLocEqInr
    have hc : (Fintype.card (ZMod Y × ZMod N' × ZMod N') : ℝ) = (Y : ℝ) * N' * N' := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * N' * N') = Real.log Y + Real.log N' + Real.log N' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * N') = Real.log Y + Real.log N' :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg hHahnSeriesIdentity, Real.log_nonneg hN1]
  have adicAbvInProof : IsDeterminedBy (submoduleSize (zMod_20 Y N')) V := by
    intro o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    funext ⟨m, hm⟩
    simp only [zMod_20, Finset.mem_insert, Finset.mem_singleton] at hm
    show o m = o' m
    rcases hm with rfl | rfl | rfl
    · rw [AbsSubLeExpectEqSumDivCardTheory.coordEqAlgebraMap (by omega), AbsSubLeExpectEqSumDivCardTheory.coordEqAlgebraMap (by omega)] at h0
      exact (AbsSubLeExpectEqSumDivCardTheory.sizeZMod _ _).injective h0
    · rw [AbsSubLeExpectEqSumDivCardTheory.coordEqAlgebraMap (by omega), AbsSubLeExpectEqSumDivCardTheory.coordEqAlgebraMap (by omega)] at h1
      exact (AbsSubLeExpectEqSumDivCardTheory.sizeZMod _ _).injective h1
    · rw [AbsSubLeExpectEqSumDivCardTheory.coordEqAlgebraMap (by omega), AbsSubLeExpectEqSumDivCardTheory.coordEqAlgebraMap (by omega)] at h2
      exact (AbsSubLeExpectEqSumDivCardTheory.sizeZMod _ _).injective h2
  have hL : ∀ v : ℤ, IsDeterminedBy (submoduleInProof_96 Y N' v) V := by
    intro v o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    simp only [submoduleInProof_96, submoduleInProof_92, submoduleInProof_95, lieLeNorm, h0, h1, h2]
  have hT : H (submoduleSize (zMod_20 Y N')) ≤ 2 * Real.log ((Y : ℝ) * N') := (logIdentityCardBoundLe hLocEqInr adicAbvInProof).trans hHV
  refine ⟨?_, fun v => ?_, ?_⟩
  · have e := radius_sq_entropyFiltration_eq_entropy (W := W) (locSubmoduleSize (zMod_20 Y N'))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))
  · have e := radius_sq_entropyFiltration_eq_entropy (W := W) (hLocEqInr.rootSharpMordellConjecture (hL v))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (logIdentityCardBoundLe hLocEqInr (hL v)).trans hHV))
  · have e := (powEqSubmoduleSize (W := W) (zMod_20 Y N')).2
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))

end ZeroFreeHalfPlane
