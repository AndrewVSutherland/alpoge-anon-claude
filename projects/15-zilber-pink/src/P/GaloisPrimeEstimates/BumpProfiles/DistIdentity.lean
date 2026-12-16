module
public import P.GaloisPrimeEstimates.BumpProfiles.NeZeroAlgebraMapCondition
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction

theorem ZModCondition_2.locInProof {m : ℕ} [NeZero m] {τ : ℝ} {E : MixedSampleSpace → ZMod m} {V : MixedSampleSpace → ℤ} (h : ZModCondition_2 τ E V) (hV : Loc V)
    (g : mixedRenamingGroup) : ZModCondition_2 τ (moveVar g E) (moveVar g V) := by
  refine ⟨h.1.locInProof g, ?_⟩
  have hA : Loc fun ω => E ω ≠ submoduleInProof_2 m V ω := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, hJImpl⟩ := hV
    refine ⟨I ∪ J, fun ω ω' hω => ?_⟩
    have h1 : E ω = E ω' := hI fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : V ω = V ω' := hJImpl fun i hi => hω i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [submoduleInProof_2, h1, h2]
  have e : (fun ω => ArithmeticProofFramework.ResidueGeometry.moveVar g E ω ≠ submoduleInProof_2 m (ArithmeticProofFramework.ResidueGeometry.moveVar g V) ω) =
      ArithmeticProofFramework.ResidueGeometry.moveVar g (fun ω => E ω ≠ submoduleInProof_2 m V ω) := rfl
  rw [e, locIdentity_2 g hA]
  exact h.2

theorem PairMemDomUpperData.distIdentity_44 (w : PairMemDomUpperData) (P : Nat.Primes) (g : mixedRenamingGroup) (y : w.A.M.F) {γ : ℝ → ℝ≥0}
    (hγ : IsBoundedWeight (P : ℕ) (aevalEqRange P γ)) {e : MixedSampleSpace → ZMod (P : ℕ)} (he : IsUniformLocal e) :
    dist (w.A.reduceFiltration P (g • y)) (w.indicatorIdentity P γ e) = dist (w.A.reduceFiltration P y) (w.indicatorIdentity P γ (moveVar g⁻¹ e)) := by
  have hb : g⁻¹ • w.indicatorIdentity P γ e = w.indicatorIdentity P γ (moveVar g⁻¹ e) := by
    unfold PairMemDomUpperData.indicatorIdentity
    rw [← Core.submoduleLocEq, (w.digits P).eqv _ hγ g⁻¹ e he]
  rw [resIdentity_7, ← smul_inv_smul g (w.indicatorIdentity P γ e), hb, _root_.dist_smul]

end ZeroFreeHalfPlane
