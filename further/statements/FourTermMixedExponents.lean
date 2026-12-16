import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Four-term equations with mixed exponents at least 7: for c, x ∈ ℤ⁴ and exponents kᵢ ≥ 7 such that the four terms
cᵢxᵢ^kᵢ sum to zero with no term and no sum of two terms vanishing (`IsNondegenerateZeroSum`), and with
gcd(x₀, …, x₃) = 1, every term satisfies |cᵢxᵢ^kᵢ| ≤ (3|c₀c₁c₂c₃|)^(ack 13 29). The exponents may differ and may be 8;
the terms are bounded, not the exponents. The hypotheses are explicit arguments of the internal theorem.
Proved in the source as `Arithmetic.SubIffFamCondition.fourTermMixedExponents_natAbs_le` (project 12). -/

namespace FourTermMixedExponents

section
noncomputable section
open Classical

def IsNondegenerateZeroSum {R : Type} [AddCommGroup R] (s : Fin 4 → R) : Prop :=
  ∑ i, s i = 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i + s j ≠ 0

end
end

def Statement : Prop :=
  ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ), (∀ i, 7 ≤ k i) → IsNondegenerateZeroSum (fun i => c i * x i ^ k i) →
    Finset.univ.gcd x = 1 → ∀ i : Fin 4, (c i * x i ^ k i).natAbs ≤ (3 * (∏ j, c j).natAbs) ^ ack 13 29

end FourTermMixedExponents
