module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

theorem existsCoprimeGcdPosOfPosLeft : CoprimeCondition_5 := by
  intro N x y z hN hx hy h
  obtain ⟨g, X, Y, hg, hXY, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left y hx)
  have inlInr : N ≠ 0 := by omega
  have hdvd : g ∣ z := by
    rw [← Nat.pow_dvd_pow_iff inlInr, ← h, mul_pow, mul_pow]
    exact Dvd.dvd.add (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl)
  obtain ⟨Z, rfl⟩ := hdvd
  refine ⟨X, Y, Z, Nat.pos_of_mul_pos_right hx, Nat.pos_of_mul_pos_right hy, hXY, ?_⟩
  have hCoeffLeN : 0 < g ^ N := pow_pos hg N
  rw [mul_pow, mul_pow, mul_pow, mul_comm (X ^ N), mul_comm (Y ^ N), ← mul_add] at h
  exact Nat.eq_of_mul_eq_mul_left hCoeffLeN h

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
