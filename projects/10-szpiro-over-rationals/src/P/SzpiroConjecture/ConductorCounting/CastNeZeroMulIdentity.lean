module
public import P.SzpiroConjecture.ConductorCounting.CommSemiringDivisorsCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Finset

private lemma mulIdentity_1022 (P Q : Prop) :
    corollariesConductorCount (P ∧ Q) = corollariesConductorCount P * corollariesConductorCount Q := by
  unfold corollariesConductorCount
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma rangeIdentity_229 {p : ℕ} (hp : 1 ≤ p) {i M : ℕ} (h : i ≤ M) :
    {a ∈ range (p ^ M) | p ^ i ∣ a} =
      (range (p ^ (M - i))).map ⟨(p ^ i * ·), mul_right_injective₀ (pow_pos hp i).ne'⟩ := by
  have hpos : 0 < p ^ i := pow_pos hp i
  have hM : p ^ M = p ^ i * p ^ (M - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  ext a
  simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk, hM]
  constructor
  · rintro ⟨ha, c, rfl⟩
    exact ⟨c, (Nat.mul_lt_mul_left hpos).1 ha, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(Nat.mul_lt_mul_left hpos).2 hc, dvd_mul_right _ _⟩

private lemma rangeEqPow_17 {p : ℕ} (hp : 1 ≤ p) {i M : ℕ} (h : i ≤ M) :
    ∑ a ∈ range (p ^ M), corollariesConductorCount ((p : ℤ) ^ i ∣ (a : ℤ)) = (p : ℝ) ^ (M - i) := by
  classical
  simp only [corollariesConductorCount, ← Nat.cast_pow, Int.natCast_dvd_natCast]
  rw [sum_boole, rangeIdentity_229 hp h, card_map, card_range, Nat.cast_pow]

theorem castNeZeroMulIdentity : RangeCondition_6 := by
  intro p hp i j M hi hj
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [rangeInProof_10, CorollariesConductorCountCondition_2, mulIdentity_1022]
  rw [← sum_mul_sum, rangeEqPow_17 hp hi, rangeEqPow_17 hp hj,
    Nat.cast_pow, div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hp0)) (pow_ne_zero _ hp0), one_mul,
    ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  omega

end Corollaries.ConductorCount
