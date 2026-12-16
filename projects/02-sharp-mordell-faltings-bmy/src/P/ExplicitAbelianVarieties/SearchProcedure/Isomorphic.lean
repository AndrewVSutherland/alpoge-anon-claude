import Mathlib.Algebra.Module.StablyFree.Basic
import P.ExplicitAbelianVarieties.ThetaFunctions.PullbackCategory
import P.ExplicitAbelianVarieties.GoodReduction.DimCondition

section

open ExplicitBounds ExplicitBounds.DimCondition ExplicitBounds.NatRecIntEquivNatTheory
namespace ExplicitAbelianVarieties

open Matrix Submodule

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem valueEqZero_206 {w : ι → F} :
    w ∈ span F R ↔ ∀ d, (∀ r ∈ R, d ⬝ᵥ r = 0) → d ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun h d k => span_le (p := LinearMap.ker (dotProductBilin F F d)) |>.2 k h, fun h =>
    by_contra fun o => ?_⟩
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  have e (v) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact h₁ (e w ▸ h _ fun r hr => (e r).trans (h₂.le (mem_map_of_mem (subset_span hr))))

end

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

theorem XIdentityGetCondition.isomorphicInProof_2 {K : intermediateFieldInProof_5} {x : AlgebraicNumbersCarrier} {A B : OverSpecGrpData K}
    (h : XIdentityGetCondition x A) (k : XIdentityGetCondition x B) :
    IsomorphicImpl A B := by
  obtain ⟨-, -, c, z, h⟩ := h
  obtain ⟨-, -, c', z', k⟩ := k
  exact isomorphicInProof c c' (fun y => (h y).trans (k y).symm) z z'

end ExplicitAbelianVarieties

end
