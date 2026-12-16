module
public import P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr

public section

namespace Corollaries

open WeierstrassCurve

private theorem powDivisibility_25 {A B a b : ℤ} {p : ℕ} (hp : p.Prime) (hPBound : 5 ≤ p)
    (hab : IsCoprime a b) (hU : (p : ℤ) ∣ corollariesInProof_6 A B ![a, b] 0)
    (hV : (p : ℤ) ∣ corollariesInProof_6 A B ![a, b] 1) :
    ¬ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 ∧
      (p : ℤ) ∣ 3 * a ^ 2 + A * b ^ 2 := by
  have realInProof_45 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  simp only [corollariesInProof_6, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_id] at hU hV
  have hb : ¬ (p : ℤ) ∣ b := by
    intro hb
    have ha4 : (p : ℤ) ∣ a ^ 4 := by
      have : a ^ 4 = (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
          b * (2 * A * a ^ 2 * b + 8 * B * a * b ^ 2 - A ^ 2 * b ^ 3) := by ring
      rw [this]
      exact dvd_add hU (dvd_mul_of_dvd_left hb _)
    exact realInProof_45.not_isUnit (hab.isUnit_of_dvd' (realInProof_45.dvd_of_dvd_pow ha4) hb)
  have hF : (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 := by
    rcases realInProof_45.dvd_or_dvd hV with lamInProof_87 | hF
    · rcases realInProof_45.dvd_or_dvd lamInProof_87 with h4 | h
      · have : p ∣ 4 := by exact_mod_cast h4
        exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
      · exact absurd h hb
    · exact hF
  refine ⟨hb, hF, realInProof_45.dvd_of_dvd_pow (n := 2) ?_⟩
  have : (3 * a ^ 2 + A * b ^ 2) ^ 2 =
      (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
        8 * a * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by ring
  rw [this]
  exact dvd_add hU (dvd_mul_of_dvd_right hF _)

private theorem eqOrNeInlDvd {p : ℕ} [Fact p.Prime] {q : ℚ} {n b : ℤ}
    {k : ℕ} (hb : ¬ (p : ℤ) ∣ b) (h : q * (b : ℚ) ^ k = n) :
    PadicValRatCondition_2 p q ∧ ((p : ℤ) ∣ n → PadicValRatCondition p q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨by simp [PadicValRatCondition_2], fun _ => Or.inl rfl⟩
  have hb0Impl : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  have hBMemRoots : (b : ℚ) ≠ 0 := by exact_mod_cast hb0Impl
  have hvalImpl : padicValRat p q = padicValInt p n := by
    rw [← padicValRat.of_int, ← h, padicValRat.mul hq (pow_ne_zero _ hBMemRoots),
      padicValRat.pow, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hb]
    simp
  refine ⟨by rw [PadicValRatCondition_2, hvalImpl]; exact_mod_cast Nat.zero_le _, fun hn => Or.inr ?_⟩
  have hn0Impl : n ≠ 0 := by
    rintro rfl
    simp [hq, hBMemRoots] at h
  rw [hvalImpl]
  have := (padicValInt_dvd_iff (p := p) 1 n).mp (by simpa using hn)
  rcases this with h0 | h1
  · exact absurd h0 hn0Impl
  · exact_mod_cast h1

theorem gcdDvdLeftGcdDvdRight : PrimeIsCoprimeCondition := by
  intro A B _ p hp hPBound P hP a b hab ⟨t, ht⟩ hdvd
  have := Fact.mk hp
  have hU : (p : ℤ) ∣ corollariesInProof_6 A B ![a, b] 0 := hdvd.trans (Int.gcd_dvd_left _ _)
  have hV : (p : ℤ) ∣ corollariesInProof_6 A B ![a, b] 1 := hdvd.trans (Int.gcd_dvd_right _ _)
  obtain ⟨hb, hF, hG⟩ := powDivisibility_25 hp hPBound hab hU hV
  have ht0Impl := congrFun ht 0
  have ht1Impl := congrFun ht 1
  cases P with
  | zero =>
    have hb0Impl : (b : ℚ) = 0 := by simpa [Affine.Point.xRep] using ht1Impl
    exact hb (by rw [show b = 0 by exact_mod_cast hb0Impl]; exact dvd_zero _)
  | some x y h =>
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, mul_one] at ht0Impl ht1Impl
    have hb0Impl : (b : ℚ) ≠ 0 := by
      intro h0
      exact hb (by rw [show b = 0 by exact_mod_cast h0]; exact dvd_zero _)
    have hx : x * (b : ℚ) ^ 1 = a := by rw [ht0Impl, ht1Impl]; ring
    have hy : y ^ 2 * (b : ℚ) ^ 3 = ((a ^ 3 + A * a * b ^ 2 + B * b ^ 3 : ℤ) : ℚ) := by
      have he := (Affine.equation_iff x y).mp h.1
      simp only [shortWeierstrass] at he
      have hy2 : y ^ 2 = x ^ 3 + A * x + B := by linear_combination he
      rw [hy2]
      push_cast
      rw [← hx]
      ring
    have hg : (3 * x ^ 2 + A) * (b : ℚ) ^ 2 = ((3 * a ^ 2 + A * b ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← hx]
      ring
    refine hP ⟨(eqOrNeInlDvd hb hx).1, ?_,
      (eqOrNeInlDvd hb hg).2 hG⟩
    rcases (eqOrNeInlDvd hb hy).2 hF with h0 | hpos
    · exact Or.inl (pow_eq_zero_iff (by norm_num) |>.mp h0)
    · refine Or.inr ?_
      rw [padicValRat.pow] at hpos
      push_cast at hpos
      omega

end Corollaries

end
