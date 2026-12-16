module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

public section

namespace Corollaries

open AbcStatement

private theorem naturalRadicalLeMul_5 (hR : NaturalRadicalCondition) {p t m : ℕ} (hp : p.Prime)
    (hm : 0 < m) : naturalRadical (p ^ t * m) ≤ p * m := by
  obtain ⟨hmul, hpowImpl, hle, -⟩ := hR
  refine (hmul _ _).trans (Nat.mul_le_mul ?_ (hle m hm))
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [pow_zero]
    exact (hle 1 one_pos).trans hp.one_le
  · rw [hpowImpl p t ht]
    exact hle p hp.pos

theorem posOfMulPosLeftNaturalRadical : NaturalInequalityAtCondition_25 := by
  intro hR ε K hε hK v w t p hvImpl hw hvw hp hAevalEqPow
  obtain ⟨m, rfl⟩ := hAevalEqPow
  have hm : 0 < m := Nat.pos_of_mul_pos_left hw
  have habc := hK v (p ^ t * m) (v + p ^ t * m) hvImpl hw hvw rfl
  have hradImpl : naturalRadical (v * (p ^ t * m) * (v + p ^ t * m)) ≤ naturalRadical (v * (v + p ^ t * m)) * (p * m) :=
    calc naturalRadical (v * (p ^ t * m) * (v + p ^ t * m))
        = naturalRadical (v * (v + p ^ t * m) * (p ^ t * m)) := by rw [mul_right_comm]
      _ ≤ naturalRadical (v * (v + p ^ t * m)) * naturalRadical (p ^ t * m) := hR.1 _ _
      _ ≤ naturalRadical (v * (v + p ^ t * m)) * (p * m) :=
        Nat.mul_le_mul_left _ (naturalRadicalLeMul_5 hR hp hm)
  have hptImpl : (p : ℝ) ^ t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have hdivImpl : ((p ^ t * m : ℕ) : ℝ) / (p : ℝ) ^ t = m := by
    push_cast
    field_simp
  have hK0 : 0 ≤ K := by
    by_contra h
    have hneg : K * (naturalRadical (v * (p ^ t * m) * (v + p ^ t * m)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpos : (0 : ℝ) < ((v + p ^ t * m : ℕ) : ℝ) := by positivity
    linarith
  rw [hdivImpl]
  refine habc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)) hK0)
  exact (Nat.cast_le.2 hradImpl).trans_eq (by push_cast; ring)

end Corollaries
