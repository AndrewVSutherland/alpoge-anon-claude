module
public import P.ThetaIntegralModels.JacobianMinorPatches.BasisDerivationCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

variable {R K C : Type} [CommRing R] [CommRing K] [Algebra R K]

private theorem mulMembership_46 (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ subalgebraInProof_24 R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem mulIdentity_1123 (x : C → Kˣ) (a c c' : C) :
    ((x c * (x c')⁻¹ : Kˣ) : K) * ((x a * (x c)⁻¹ : Kˣ) : K) = ((x a * (x c')⁻¹ : Kˣ) : K) := by
  rw [← Units.val_mul, mul_comm (x c * _), mul_assoc, inv_mul_cancel_left]

private theorem isUnitMemSubalgebra (x : C → Kˣ) (o : C) (ho : x o = 1)
    (htop : Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) = ⊤) (c : C) (v : K) :
    ∃ τ ∈ subalgebraInProof_24 R x c, IsUnit τ ∧ τ * v ∈ subalgebraInProof_24 R x c := by
  have hvImpl : v ∈ Algebra.adjoin R (Set.range (fun a => (x a : K)) ∪
      Set.range fun a => (((x a)⁻¹ : Kˣ) : K)) := htop ▸ Algebra.mem_top
  induction hvImpl using Algebra.adjoin_induction with
  | mem v hvImpl =>
    rcases hvImpl with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨_, mulMembership_46 x o c, Units.isUnit _, ?_⟩
      rw [ho, one_mul, ← Units.val_mul, mul_comm]
      exact mulMembership_46 x a c
    · refine ⟨_, mulMembership_46 x a c, Units.isUnit _, ?_⟩
      rw [← Units.val_mul, mul_right_comm, mul_inv_cancel, one_mul, ← one_mul (x c)⁻¹, ← ho]
      exact mulMembership_46 x o c
  | algebraMap r =>
    exact ⟨1, one_mem _, isUnit_one, by simp⟩
  | add v w _ _ hvImpl hw =>
    obtain ⟨τ, hτ, hSupportedEqBy, hMulIdentity_12⟩ := hvImpl
    obtain ⟨σ, hσ, hMapMulIdentity, algebraMapInProof_169⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, hSupportedEqBy.mul hMapMulIdentity, ?_⟩
    convert add_mem (mul_mem hσ hMulIdentity_12) (mul_mem hτ algebraMapInProof_169) using 1
    ring
  | mul v w _ _ hvImpl hw =>
    obtain ⟨τ, hτ, hSupportedEqBy, hMulIdentity_12⟩ := hvImpl
    obtain ⟨σ, hσ, hMapMulIdentity, algebraMapInProof_169⟩ := hw
    refine ⟨τ * σ, mul_mem hτ hσ, hSupportedEqBy.mul hMapMulIdentity, ?_⟩
    convert mul_mem hMulIdentity_12 algebraMapInProof_169 using 1
    ring

private theorem castRingHomMemIdeal (x : C → Kˣ) (c c' : C) (v : K)
    (hvImpl : v ∈ subalgebraInProof_24 R x c) :
    ∃ N : ℕ, ((x c * (x c')⁻¹ : Kˣ) : K) ^ N * v ∈ subalgebraInProof_24 R x c' := by
  have hr := mulMembership_46 (R := R) x c c'
  unfold subalgebraInProof_24 at hvImpl
  induction hvImpl using Algebra.adjoin_induction with
  | mem v hvImpl =>
    obtain ⟨a, rfl⟩ := hvImpl
    exact ⟨1, by rw [pow_one, mulIdentity_1123]; exact mulMembership_46 x a c'⟩
  | algebraMap r => exact ⟨0, by simp⟩
  | add v w _ _ hvImpl hw =>
    obtain ⟨M, hM⟩ := hvImpl
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert add_mem (mul_mem (pow_mem hr N) hM) (mul_mem (pow_mem hr M) hN) using 1
    ring
  | mul v w _ _ hvImpl hw =>
    obtain ⟨M, hM⟩ := hvImpl
    obtain ⟨N, hN⟩ := hw
    refine ⟨M + N, ?_⟩
    convert mul_mem hM hN using 1
    ring

theorem arithmeticAbelianHeights_235 : AdjoinRangeCondition_8 :=
  fun _ _ _ _ _ _ x o ho =>
    ⟨fun htop c v => isUnitMemSubalgebra x o ho htop c v,
      fun c c' v hvImpl => castRingHomMemIdeal x c c' v hvImpl⟩

end Arithmetic.AbelianHeights.PDerivationLifts
