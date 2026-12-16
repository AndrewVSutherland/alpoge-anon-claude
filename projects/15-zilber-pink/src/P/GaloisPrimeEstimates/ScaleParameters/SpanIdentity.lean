module
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (A : ArithmeticGaussianGeometry) {κ : Type} [Fintype κ] {Γ : κ → Type} {submoduleExpIdentity_31 : ∀ k, MixedSampleSpace → Γ k}

theorem spanIdentity_83 (hX : MutuallyIndependent submoduleExpIdentity_31) (a b f : κ → A.M.F)
    (ha : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (a k) ∧ (a k).firstMoment = 0) (hb : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (b k) ∧ (b k).firstMoment = 0)
    (hf : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (f k) ∧ (f k).firstMoment = 0) (r : ℝ≥0) :
    (boxSum Finset.univ a ⊞₂ r • boxSum Finset.univ f) ⊞₂ (boxSum Finset.univ b ⊞₂ r • boxSum Finset.univ f) =
      boxSum Finset.univ fun k => (a k ⊞₂ r • f k) ⊞₂ (b k ⊞₂ r • f k) := by
  have hrf : ∀ k, r • f k ∈ submoduleMatrix_14 A (submoduleExpIdentity_31 k) := fun k => (submoduleMatrix_19 A (submoduleExpIdentity_31 k)).smul r (f k) (hf k)
  have haf : ∀ k, a k ⊞₂ r • f k ∈ submoduleMatrix_14 A (submoduleExpIdentity_31 k) :=
    fun k => (submoduleMatrix_19 A (submoduleExpIdentity_31 k)).box (a k) (ha k) (r • f k) (hrf k)
  have hbf : ∀ k, b k ⊞₂ r • f k ∈ submoduleMatrix_14 A (submoduleExpIdentity_31 k) :=
    fun k => (submoduleMatrix_19 A (submoduleExpIdentity_31 k)).box (b k) (hb k) (r • f k) (hrf k)
  rw [spanIdentity_3, (distIdentity_18 A hX (fun k => ha k) hrf).2, (distIdentity_18 A hX (fun k => hb k) hrf).2,
    (distIdentity_18 A hX haf hbf).2]

theorem spanIdentity_49 (hX : MutuallyIndependent submoduleExpIdentity_31) (s f : κ → A.M.F) (hs : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (s k) ∧ (s k).firstMoment = 0)
    (hf : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (f k) ∧ (f k).firstMoment = 0) (r : ℝ≥0) :
    boxSum Finset.univ s ⊞₂ (2 * r) • boxSum Finset.univ f = boxSum Finset.univ fun k => s k ⊞₂ (2 * r) • f k := by
  have h2f : ∀ k, (2 * r) • f k ∈ submoduleMatrix_14 A (submoduleExpIdentity_31 k) :=
    fun k => (submoduleMatrix_19 A (submoduleExpIdentity_31 k)).smul (2 * r) (f k) (hf k)
  rw [spanIdentity_3, (distIdentity_18 A hX (fun k => hs k) h2f).2]

theorem distIdentity_25 (hX : MutuallyIndependent submoduleExpIdentity_31) (x x' : κ → A.M.F) (hx : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (x k) ∧ (x k).firstMoment = 0)
    (hx' : ∀ k, IsFixedByStabilizer (submoduleExpIdentity_31 k) (x' k) ∧ (x' k).firstMoment = 0) :
    dist (boxSum Finset.univ x) (boxSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (distIdentity_18 A hX (fun k => hx k) (fun k => hx' k)).1

theorem spanIdentity_11 {Δ : κ → Type} {V : ∀ k, MixedSampleSpace → Δ k} (hV : MutuallyIndependent V) (hL : ∀ k, Loc (V k)) :
    boxSum Finset.univ (fun k => entropyFiltration A.toGaussianGeometry (V k)) = entropyFiltration A.toGaussianGeometry (fun ω k => V k ω) := by
  rw [← yIdentity A.toGaussianGeometry hV hL]
  simp [normLeBoundedContinuousFunction]

end ZeroFreeHalfPlane
