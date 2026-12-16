import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.ContainsSpecialLinear
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem symIdentity_12 {G : ℕ} (v : submoduleInProof_9 G) : (sym v).IsSymm := IsSymm.ext fun i j => by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
  · rfl
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
theorem symIdentity_2 {G : ℕ} {τ : Pt G} (h : τ.IsSymm) : sym (isTranscendenceBasisEqTrdeg τ) = τ := by
  ext i j
  by_cases e : i ≤ j
  · simp only [sym, of_apply, dif_pos e, isTranscendenceBasisEqTrdeg]
  · simp only [sym, of_apply, dif_neg e, isTranscendenceBasisEqTrdeg, h.apply]
theorem symEqV {G : ℕ} (v : submoduleInProof_9 G) : isTranscendenceBasisEqTrdeg (sym v) = v := funext fun p => by simp only [isTranscendenceBasisEqTrdeg, sym, of_apply, dif_pos p.2]
theorem symIdentity_32 {G : ℕ} (v z : submoduleInProof_9 G) (t : ℂ) : sym (v + t • z) = sym v + t • sym z := by
  ext i j
  by_cases e : i ≤ j <;> simp [sym, e]

end OptimalSubvarieties.UniformizingMaps.MatrixSubringIdentityCondition
