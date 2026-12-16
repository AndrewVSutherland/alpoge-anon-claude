import Mathlib

set_option autoImplicit false
namespace UniformPoints.ToRatAlgebraDivisionRingTheory
def comapIdentity (N B m : ℕ) : ℕ := (N * (B * N * (2 * N * m) + (N * (B * (B + B)) * B + 1) * m + B * B) + N * (B * (B + B))) * B + (B + 1) * B
theorem computableGtComapIdentity : Computable fun σ => comapIdentity σ σ σ := by
  have a : ∀ {f g : ℕ → ℕ}, Primrec f → Primrec g → Primrec fun σ => f σ + g σ := Primrec.nat_add.comp
  have m : ∀ {f g : ℕ → ℕ}, Primrec f → Primrec g → Primrec fun σ => f σ * g σ := Primrec.nat_mul.comp
  have i : Primrec fun σ : ℕ => σ := .id
  have t := m i (m i (a i i))
  exact (a (m (a (m i (a (a (m (m i i) (m (m (.const 2) i) i)) (m (a (m t i) (.const 1)) i)) (m i i))) t) i) (m (a i (.const 1)) i)).to_comp
theorem submoduleBound_32 {k K : Type} [Field k] [Field K] [Algebra k K] (S : Set K) {N m σ : ℕ} (a : N ≤ σ) (b : m ≤ σ) :
    Submodule.span k (insert 1 S) ^ comapIdentity N σ m ≤ Submodule.span k (insert 1 S) ^ comapIdentity σ σ σ :=
  pow_le_pow_right' (Submodule.one_le.2 (Submodule.subset_span (.inl rfl))) (by unfold comapIdentity; gcongr)
end UniformPoints.ToRatAlgebraDivisionRingTheory
