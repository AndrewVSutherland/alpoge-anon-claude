module

public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition2

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

private theorem mulIdentity_973 (q : ℚ) {D : ℕ} (h : q.den ∣ D) : ∃ n : ℤ, (n : ℚ) = D * q := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨q.num * k, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num q]
  ring

private theorem polynomialEqCoeff (E : WeierstrassCurve ℚ) :
    ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ), W.baseChange ℚ = C • E := by
  set D : ℕ := E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den with hD
  have hD0 : (D : ℚ) ≠ 0 := by positivity
  obtain ⟨n₁, h₁⟩ := mulIdentity_973 E.a₁ (D := D) ⟨E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den,
    by rw [hD]; ring⟩
  obtain ⟨n₂, h₂⟩ := mulIdentity_973 E.a₂ (D := D) ⟨E.a₁.den * E.a₃.den * E.a₄.den * E.a₆.den,
    by rw [hD]; ring⟩
  obtain ⟨n₃, h₃⟩ := mulIdentity_973 E.a₃ (D := D) ⟨E.a₁.den * E.a₂.den * E.a₄.den * E.a₆.den,
    by rw [hD]; ring⟩
  obtain ⟨n₄, h₄⟩ := mulIdentity_973 E.a₄ (D := D) ⟨E.a₁.den * E.a₂.den * E.a₃.den * E.a₆.den,
    by rw [hD]; ring⟩
  obtain ⟨hValueNeZero_33, h₆⟩ := mulIdentity_973 E.a₆ (D := D) ⟨E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den,
    by rw [hD]; ring⟩
  refine ⟨⟨Units.mk0 (D : ℚ)⁻¹ (inv_ne_zero hD0), 0, 0, 0⟩,
    ⟨n₁, n₂ * D, n₃ * D ^ 2, n₄ * D ^ 3, hValueNeZero_33 * D ^ 5⟩, ?_⟩
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, h₁, h₂, h₃, h₄, h₆] <;> ring

theorem variableChangeWeierstrassCurve : CorollariesCondition_412 := by
  intro hinv E _
  classical
  have hex : ∃ n : ℕ, ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
      W.baseChange ℚ = C • E ∧ W.Δ.natAbs = n := by
    obtain ⟨C, W, hW⟩ := polynomialEqCoeff E
    exact ⟨_, C, W, hW, rfl⟩
  obtain ⟨C, W, hW, hn⟩ := Nat.find_spec hex
  refine ⟨C, W, hW, fun C' W' hW' ↦ ?_, by rw [hW, hinv]⟩
  have hle := Nat.find_min' hex ⟨C' * C, W', by rw [hW', hW, mul_smul], rfl⟩
  rw [← hn] at hle
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast hle

end Corollaries
