module
public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]} {k : ℕ}

private lemma powDvdY_3 (hD : PrimeCondition_13)
    (hW : HasCoefficientOrders W 1 1 (k + 3) (k + 3) (2 * k + 5)) {x y : ℤ_[p]}
    (hP : ToAffineEquationCondition W x y) (hx : (p : ℤ_[p]) ^ (k + 2) ∣ x) : (p : ℤ_[p]) ^ (k + 3) ∣ y := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩⟩ := hW
  obtain ⟨u, rfl⟩ := hx
  have hE := (W.toAffine.equation_iff _ y).1 hP.1
  refine hD p y (W.a₁ * ((p : ℤ_[p]) ^ (k + 2) * u) + W.a₃) (k + 2)
    ⟨a * u + c, by linear_combination ((p : ℤ_[p]) ^ (k + 2) * u) * ha + hc⟩
    ⟨(p : ℤ_[p]) ^ (k + 1) * u ^ 3 + b * u ^ 2 + d * u + e, ?_⟩
  linear_combination hE + ((p : ℤ_[p]) ^ (k + 2) * u) ^ 2 * hb +
    ((p : ℤ_[p]) ^ (k + 2) * u) * hd + he

private lemma powDivisibility_39 (hD : PrimeCondition_13)
    (hW : HasCoefficientOrders W 1 1 (k + 3) (k + 3) (2 * k + 5)) {x y : ℤ_[p]}
    (hP : ToAffineEquationCondition W x y) (hx : (p : ℤ_[p]) ^ (k + 2) ∣ x) :
    (p : ℤ_[p]) ^ (2 * k + 6) ∣ W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  obtain ⟨v, rfl⟩ := powDvdY_3 hD hW hP hx
  have hE := (W.toAffine.equation_iff x _).1 hP.1
  obtain ⟨⟨a, ha⟩, -, ⟨c, hc⟩, -, -⟩ := hW
  obtain ⟨u, rfl⟩ := hx
  refine ⟨v * (v + a * u + c) - (p : ℤ_[p]) ^ k * u ^ 3, ?_⟩
  linear_combination -hE + ((p : ℤ_[p]) ^ (k + 2) * u) * ((p : ℤ_[p]) ^ (k + 3) * v) * ha +
    ((p : ℤ_[p]) ^ (k + 3) * v) * hc

private lemma powDvdAdd_7 (h₂ : (p : ℤ_[p]) ^ 1 ∣ W.a₂)
    (hAevalNeZero_3 : ¬ (p : ℤ_[p]) ^ (2 * k + 7) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) {x : ℤ_[p]}
    (hx : (p : ℤ_[p]) ^ (2 * k + 6) ∣ W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) :
    ¬ (p : ℤ_[p]) ^ (k + 4) ∣ 2 * W.a₂ * x + W.a₄ := by
  rintro ⟨w, hw⟩
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨g, hg⟩ := hx
  refine hAevalNeZero_3 ⟨(p : ℤ_[p]) * w ^ 2 - 4 * b * g, ?_⟩
  linear_combination (2 * W.a₂ * x + W.a₄ + (p : ℤ_[p]) ^ (k + 4) * w) * hw - 4 * W.a₂ * hg -
    4 * (p : ℤ_[p]) ^ (2 * k + 6) * g * hb

private lemma powDivisibilityLamSubmodule (hD : PrimeCondition_13)
    (hW : HasCoefficientOrders W 1 1 (k + 3) (k + 3) (2 * k + 5))
    (hAevalNeZero_3 : ¬ (p : ℤ_[p]) ^ (2 * k + 7) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) {A : Set ℤ_[p]}
    (hA : ∀ x ∈ A, (p : ℤ_[p]) ^ (k + 2) ∣ x)
    (hdiff : ∀ x₁ ∈ A, ∀ x₂ ∈ A, (p : ℤ_[p]) ^ (k + 4) ∣ W.a₂ * (x₁ - x₂)) :
    CorollariesCondition_62 W A := by
  intro x₁ y₁ x₂ y₂ hP₁ hP₂ hx₁ hx₂
  have hy₁ := powDvdY_3 hD hW hP₁ (hA x₁ hx₁)
  have hy₂ := powDvdY_3 hD hW hP₂ (hA x₂ hx₂)
  have hN := powDvdAdd_7 hW.2.1 hAevalNeZero_3
    (powDivisibility_39 hD hW hP₁ (hA x₁ hx₁))
  obtain ⟨⟨a, ha⟩, -, ⟨c, hc⟩, -, -⟩ := hW
  obtain ⟨u₁, rfl⟩ := hA x₁ hx₁
  obtain ⟨lamSubmodule, rfl⟩ := hA x₂ hx₂
  obtain ⟨v₁, rfl⟩ := hy₁
  obtain ⟨v₂, rfl⟩ := hy₂
  refine ⟨k + 3, ⟨v₁ + v₂ + a * u₁ + c, ?_⟩, fun ⟨w, hw⟩ ↦ hN ?_⟩
  · linear_combination ((p : ℤ_[p]) ^ (k + 2) * u₁) * ha + hc
  · obtain ⟨z, hz⟩ := hdiff _ hx₁ _ hx₂
    refine ⟨w - (p : ℤ_[p]) ^ k * (u₁ ^ 2 + u₁ * lamSubmodule + lamSubmodule ^ 2) + z + a * v₂, ?_⟩
    linear_combination hw + hz + ((p : ℤ_[p]) ^ (k + 3) * v₂) * ha

private lemma powDivisibility_32 (hD : PrimeCondition_13)
    (hW : HasCoefficientOrders W 1 1 (k + 3) (k + 3) (2 * k + 5)) {x y x₀ y₀ : ℤ_[p]}
    (hP : ToAffineEquationCondition W x y) (hx : (p : ℤ_[p]) ^ (k + 2) ∣ x) (hP₀ : ToAffineEquationCondition W x₀ y₀)
    (hx₀ : (p : ℤ_[p]) ^ (k + 2) ∣ x₀) :
    (p : ℤ_[p]) ^ (k + 3) ∣ x - x₀ ∨ (p : ℤ_[p]) ^ (k + 4) ∣ W.a₂ * (x + x₀) + W.a₄ := by
  obtain ⟨g, hg⟩ := powDivisibility_39 hD hW hP hx
  obtain ⟨g₀, hg₀⟩ := powDivisibility_39 hD hW hP₀ hx₀
  obtain ⟨t, ht⟩ := dvd_sub hx hx₀
  have hq : (p : ℤ_[p]) ^ (k + 2) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have htsImpl : (p : ℤ_[p]) ^ (k + 4) ∣ t * (W.a₂ * (x + x₀) + W.a₄) := by
    refine ⟨g - g₀, mul_left_cancel₀ hq ?_⟩
    linear_combination -(W.a₂ * (x + x₀) + W.a₄) * ht + hg - hg₀
  by_cases hptImpl : (p : ℤ_[p]) ∣ t
  · left
    rw [ht, pow_succ]
    exact mul_dvd_mul_left _ hptImpl
  · exact Or.inr (PadicInt.prime_p.pow_dvd_of_dvd_mul_left _ hptImpl htsImpl)

theorem hasStarOrdersSatisfiesStar : PrimeConditionCondition_35 := by
  intro hD hS hPosIdentity p _ W n hn hn₁ hT
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨n / 2 - 1, by obtain ⟨j, rfl⟩ := hn; omega⟩
  obtain ⟨hst, hAevalNeZero_3⟩ : HasStarOrders W (2 * k + 2) ∧ SatisfiesStarCondition W (2 * k + 2) := hT
  have logHeightLeFinrank : ¬ Odd (2 * k + 2) := Nat.not_odd_iff_even.2 ⟨k + 1, by ring⟩
  simp only [SatisfiesStarCondition, logHeightLeFinrank, ↓reduceIte] at hAevalNeZero_3
  replace hAevalNeZero_3 : ¬ (p : ℤ_[p]) ^ (2 * k + 7) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ := hAevalNeZero_3
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hst.1
  have hW : HasCoefficientOrders W 1 1 (k + 3) (k + 3) (2 * k + 5) :=
    ⟨h₁, h₂, by convert h₃ using 2; omega, by convert h₄ using 2; omega, h₆⟩
  have primeCondition_24 (x y : ℤ_[p]) (hP : ToAffineEquationCondition W x y) :
      (p : ℤ_[p]) ^ 2 ∣ x + W.a₂ ∨ (p : ℤ_[p]) ^ (k + 2) ∣ x := by
    have := (hS p W (2 * k + 2) (by omega) hst x y hP).2
    convert this using 3
    omega
  have hCardBound_12 := hPosIdentity p W (2 * k + 2) (by omega) hst
  by_cases hex : ∃ x₀ y₀, ToAffineEquationCondition W x₀ y₀ ∧ (p : ℤ_[p]) ^ (k + 2) ∣ x₀
  · obtain ⟨x₀, y₀, hP₀, hx₀⟩ := hex
    refine ⟨[{x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂},
      {x | (p : ℤ_[p]) ^ (k + 2) ∣ x ∧ (p : ℤ_[p]) ^ (k + 3) ∣ x - x₀},
      {x | (p : ℤ_[p]) ^ (k + 2) ∣ x ∧ (p : ℤ_[p]) ^ (k + 4) ∣ W.a₂ * (x + x₀) + W.a₄}], [],
      ?_, by simp, ?_, by simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro A (rfl | rfl | rfl)
      · exact hCardBound_12
      · refine powDivisibilityLamSubmodule hD hW hAevalNeZero_3 (fun x hx ↦ hx.1) fun x₁ hx₁ x₂ hx₂ ↦ ?_
        rw [pow_succ, mul_comm W.a₂, ← sub_sub_sub_cancel_right x₁ x₂ x₀]
        exact mul_dvd_mul (dvd_sub hx₁.2 hx₂.2) (pow_one (p : ℤ_[p]) ▸ h₂)
      · refine powDivisibilityLamSubmodule hD hW hAevalNeZero_3 (fun x hx ↦ hx.1) fun x₁ hx₁ x₂ hx₂ ↦ ?_
        convert dvd_sub hx₁.2 hx₂.2 using 1
        ring
    · intro x y hP
      refine Or.inl ?_
      rcases primeCondition_24 x y hP with h | h
      · exact ⟨_, List.mem_cons_self .., h⟩
      · rcases powDivisibility_32 hD hW hP h hP₀ hx₀ with h' | h'
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h, h'⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h, h'⟩
  · refine ⟨[{x | (p : ℤ_[p]) ^ 2 ∣ x + W.a₂}], [], by simpa using hCardBound_12, by simp, ?_, by simp⟩
    intro x y hP
    refine Or.inl ⟨_, List.mem_cons_self .., ?_⟩
    exact (primeCondition_24 x y hP).resolve_right fun h ↦ hex ⟨x, y, hP, h⟩

end Corollaries
