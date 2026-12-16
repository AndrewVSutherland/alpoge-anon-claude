module
public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition2

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

section dvdMulOfDvdRight_2

variable {R : Type*} [CommRing R] {q x y : R} {k l m : ℕ}

private lemma powDvdMul_2 (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) : q ^ (m + l) ∣ x * y :=
  pow_add q m l ▸ mul_dvd_mul hx hy

private lemma powDvdMul (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (powDvdMul_2 hx hy)

private lemma powDivisibility_8 (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma powIff_13 :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable [IsDomain R]

private lemma powIff_2 (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma powDivisibility_5 (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, hvImpl⟩ := hy
  rw [powIff_2 hq] at hu hvImpl
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    powIff_2 hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu hvImpl⟩

end dvdMulOfDvdRight_2

theorem h2EvenOrOdd : PrimeWeierstrassCurveCondition_42 := by
  intro p _ W n _ ⟨⟨h1, h2, h3, h4, h6Impl⟩, h2'⟩ hAevalNeZero_3
  suffices h : (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.b₈ from h
  rcases Nat.even_or_odd n with he | ho
  · have ht : ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ := by
      simpa [SatisfiesStarCondition, Nat.not_odd_iff_even.2 he] using hAevalNeZero_3
    obtain ⟨k, rfl⟩ := he
    have hd : (p : ℤ_[p]) ^ (k + k + 4) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ :=
      dvd_sub (sq W.a₄ ▸ powDvdMul (by omega) h4 h4)
        (powDvdMul (by omega) (dvd_mul_of_dvd_right h2 4) h6Impl)
    rw [show W.b₈ = -(W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) +
        (W.a₁ * W.a₁ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * (W.a₃ * W.a₃)) by rw [b₈]; ring]
    refine powDivisibility_8 (powIff_13.2 ⟨hd, ht⟩) (dvd_add (dvd_sub ?_ ?_) ?_)
    · exact powDvdMul (by omega) (powDvdMul_2 h1 h1) h6Impl
    · exact powDvdMul (by omega) (powDvdMul_2 h1 h3) h4
    · exact powDvdMul (by omega) h2 (powDvdMul_2 h3 h3)
  · have ht : ¬ (p : ℤ_[p]) ^ (n + 3 + 1) ∣ W.b₆ := by
      simpa [SatisfiesStarCondition, ho] using hAevalNeZero_3
    obtain ⟨k, rfl⟩ := ho
    have hVAddEqB : (p : ℤ_[p]) ^ (2 * k + 1 + 3) ∣ W.b₆ := by
      rw [b₆, sq]
      exact dvd_add (powDvdMul (by omega) h3 h3) (dvd_mul_of_dvd_right h6Impl 4)
    have hmainImpl := powDivisibility_5 PadicInt.prime_p ⟨h2, h2'⟩ ⟨hVAddEqB, ht⟩
    rw [show 1 + (2 * k + 1 + 3) = 2 * k + 1 + 4 by omega] at hmainImpl
    rw [show W.b₈ = W.a₂ * W.b₆ + (W.a₁ * W.a₁ * W.a₆ - W.a₁ * W.a₃ * W.a₄ - W.a₄ * W.a₄) by
      rw [b₈, b₆]; ring]
    refine powDivisibility_8 hmainImpl (dvd_sub (dvd_sub ?_ ?_) ?_)
    · exact powDvdMul (by omega) (powDvdMul_2 h1 h1) h6Impl
    · exact powDvdMul (by omega) (powDvdMul_2 h1 h3) h4
    · exact powDvdMul (by omega) h4 h4

end Corollaries
