module
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ShiftPreorder
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelEqENNReal

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

theorem valueNonneg_86 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l :=
  PreorderWithTopTheory.valueNonneg_86 τ φ v l

theorem monoLevel : Nonempty τ.SubMonoMonotoneShiftData := by
  classical
  choose M U mono val using fun i : Finset T × ℝ => PreorderWithTopTheory.relEqENNReal_24 τ i.1 i.2
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset T × ℝ))
  have factorialBound : ∀ a, ∀ᶠ i in (𝒰 : Filter (Finset T × ℝ)), a ≤ i := fun a =>
    Ultrafilter.of_le _ (eventually_ge_atTop a)
  obtain ⟨N, ψ, -, lim⟩ := FiniteMassSubmoduleSystem.surjectiveGtRel 𝒰 (fun i => (M i).toMeasuredSubmoduleSystem)
    ⟨fun k : ℕ => {i | (k : ℝ) ≤ i.2}, fun k => (factorialBound (∅, k)).mono fun _ h => h.2,
      Set.eq_empty_of_forall_notMem fun i hi => (exists_nat_gt i.2).elim fun k hk =>
        absurd (Set.mem_iInter.1 hi k) (not_le.2 hk)⟩
  refine ⟨⟨N, fun t => ψ.app Unit (SubmoduleSystem.productSubmodulesSub fun i => U i t),
    fun a b h => ψ.mono (SubmoduleSystem.iffSubIffSub.2 fun i => mono i h), fun φ ρ κ _ _ v l => ?_⟩⟩
  rw [← PreorderWithTopTheory.appIdentity_34 ψ v (fun k => SubmoduleSystem.productSubmodulesSub fun i => U i (l k)), PreorderWithTopTheory.aIdentityAppIdentityGt_2, ← ψ.appIdentity_11,
    PreorderWithTopTheory.aIdentityAppIdentityGt]
  refine tendsto_nhds_unique (lim ρ _ _) (tendsto_const_nhds.congr' ?_)
  refine (factorialBound (insert (τ.sh (-φ) τ.o) (Finset.univ.image l), φ)).mono fun i h => ?_
  have hs : _ ⊆ i.1 := h.1
  refine (val i φ h.2 v l (hs (Finset.mem_insert_self _ _)) fun k => hs ?_).symm
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem l (Finset.mem_univ k))
end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
