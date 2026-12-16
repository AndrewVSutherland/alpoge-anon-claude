module
public import P.BoxTileEstimates.SaturatedSystems.SysCone
import P.ResidueGeometry.ResidueApproximation.ZModInr
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.SysMeasurableSumTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

theorem addGt_34 {m N : ℕ} [NeZero N] {E : MixedSampleSpace → Unit × Fin (m + 1) → ZMod N} (hE : IsUniformLocal E) :
    IsUniformLocal fun o (i : Fin (m + 1)) => E o ((), i) := by
  have h := ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.submoduleIndep hE
    ((Equiv.uniqueProd (Fin (m + 1)) Unit).arrowCongr (Equiv.refl (ZMod N)))
  convert h using 1
  funext o i
  simp [Equiv.arrowCongr_apply, Equiv.uniqueProd]

theorem hEAddGt {w : ZeroFreeHalfPlane.PairMemDomUpperData} (r m k n : ℕ) (g : TendstoFinsetSumCondition) (i₀ kl hMap : ℕ) (P : Nat.Primes)
    (hP : 7 ≤ (P : ℕ)) (hmn : m ≤ n) {δ : ℝ}
    {x : (MixedSampleSpace → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F}
    (h : DistSubmoduleCondition δ x fun E => boxSum Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • entropyFiltration (w.core P).W' fun o => E o α) ⊞₂
      ZeroFreeHalfPlane.Cone.lNeCard (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap ((0 : Fin 1), i)) fun o i => E o ((), i)) :
    DistSubmoduleCondition δ x (coreInProof_21 (w := w) r m k n g i₀ kl hMap P) := by
  intro E E' hE
  have hEImpl : IsUniformLocal E' := ExportDependsOnTheory.submoduleHASubmodule hE
  rw [coreInProof_72 r m k n g i₀ kl hMap P hP hmn E' (addGt_34 hEImpl)]
  exact h E E' hE

end ArtinLSeries.FullImpl.SysMeasurableSumTheory
