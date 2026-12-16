module
public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

private lemma primeConditionIdentity_3 (n : ℕ) :
    ∀ A B : ℤ, A.natAbs + B.natAbs = n → (A ≠ 0 ∨ B ≠ 0) → ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧
      A = (d : ℤ) ^ 4 * A' ∧ B = (d : ℤ) ^ 6 * B' ∧ PrimeCondition A' B' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hAB
  by_cases hred : PrimeCondition A B
  · exact ⟨1, A, B, le_rfl, by simp, by simp, hred⟩
  simp only [PrimeCondition, not_forall, not_not] at hred
  obtain ⟨p, hp, ⟨A₁, rfl⟩, ⟨B₁, rfl⟩⟩ := hred
  have hNeInProof : A₁ ≠ 0 ∨ B₁ ≠ 0 := hAB.imp right_ne_zero_of_mul right_ne_zero_of_mul
  have h4 : 1 < p ^ 4 := Nat.one_lt_pow (by norm_num) hp.one_lt
  have h6Impl : 1 < p ^ 6 := Nat.one_lt_pow (by norm_num) hp.one_lt
  have hlt : A₁.natAbs + B₁.natAbs < n := by
    subst hn
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    rcases hNeInProof with hA | hB
    · have := lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hA) h4
      have := Nat.le_mul_of_pos_left B₁.natAbs (by omega : 0 < p ^ 6)
      omega
    · have := Nat.le_mul_of_pos_left A₁.natAbs (by omega : 0 < p ^ 4)
      have := lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hB) h6Impl
      omega
  obtain ⟨d, A', B', hd, rfl, rfl, hr⟩ := ih _ hlt A₁ B₁ rfl hNeInProof
  exact ⟨p * d, A', B', Nat.mul_pos hp.pos hd, by push_cast; ring, by push_cast; ring, hr⟩

theorem notOrNotNot : PrimeConditionCondition_38 := by
  intro A B hD
  refine primeConditionIdentity_3 _ A B rfl ?_
  by_contra h
  simp only [not_or, not_not] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [negCubicDiscr] at hD

end Corollaries.ConductorCount
