module
public import P.SzpiroConjecture.CanonicalHeightBounds.PrimeConditionCondition

public section

namespace Corollaries

open WithZero

variable {p : ℕ} [Fact p.Prime]

private lemma padicValuationEqExp_2 {x : ℚ} (hx : x ≠ 0) :
    Rat.padicValuation p x = exp (-padicValRat p x) := by
  simp [Rat.padicValuation, hx]

private lemma padicValuationIff_4 (x : ℚ) :
    Rat.padicValuation p x ≤ 1 ↔ PadicValRatCondition_2 p x := by
  unfold PadicValRatCondition_2
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [padicValuationEqExp_2 hx, ← exp_zero, exp_le_exp]
    omega

private lemma padicValuationIff_2 (x : ℚ) :
    Rat.padicValuation p x < 1 ↔ PadicValRatCondition p x := by
  unfold PadicValRatCondition
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [padicValuationEqExp_2 hx, ← exp_zero, exp_lt_exp]
    simp only [hx, false_or]
    omega

private lemma padicValuationEqExp {m : ℤ} (hm : m ≠ 0) :
    Rat.padicValuation p (m : ℚ) = exp (-(padicValInt p m : ℤ)) := by
  rw [padicValuationEqExp_2 (by exact_mod_cast hm), padicValRat.of_int]

private lemma padicValuationIffPow (m : ℤ) (k : ℕ) :
    Rat.padicValuation p (m : ℚ) ≤ exp (-(k : ℤ)) ↔ (p : ℤ) ^ k ∣ m := by
  rw [padicValInt_dvd_iff]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [padicValuationEqExp hm, exp_le_exp]
    simp only [hm, false_or]
    omega

private lemma padicValuationLeOne (m : ℤ) : Rat.padicValuation p (m : ℚ) ≤ 1 := by
  rw [Rat.padicValuation_cast]
  exact Int.padicValuation_le_one p m

private lemma padicValuationIff_3 (m : ℤ) :
    Rat.padicValuation p (m : ℚ) < 1 ↔ (p : ℤ) ∣ m := by
  rw [Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]

private lemma padicValuationEqOne_3 {m : ℤ} (h : ¬ (p : ℤ) ∣ m) :
    Rat.padicValuation p (m : ℚ) = 1 := by
  rw [Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
  exact h

private lemma padicValuationEqOne (hPBound : 5 ≤ p) : Rat.padicValuation p 2 = 1 := by
  have h2 : (2 : ℚ) = ((2 : ℤ) : ℚ) := by norm_num
  rw [h2]
  refine padicValuationEqOne_3 fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma padicValuationEqOne_2 (hPBound : 5 ≤ p) : Rat.padicValuation p 3 = 1 := by
  have h3 : (3 : ℚ) = ((3 : ℤ) : ℚ) := by norm_num
  rw [h3]
  refine padicValuationEqOne_3 fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma padicValuationIff {A B : ℤ} (P : ShortWeierstrassPoint A B) :
    corollariesInProof_30 p P ↔
      weierstrassCurveToAffine (Rat.padicValuation p) (A := (A : ℚ)) (B := (B : ℚ)) P := by
  cases P with
  | zero => exact Iff.rfl
  | some x y h =>
    show PadicValRatCondition_2 p x ∧ PadicValRatCondition p y ∧ PadicValRatCondition p (3 * x ^ 2 + A) ↔
      Rat.padicValuation p x ≤ 1 ∧ Rat.padicValuation p y < 1 ∧
        Rat.padicValuation p (3 * x ^ 2 + A) < 1
    rw [padicValuationIff_4, padicValuationIff_2,
      padicValuationIff_2]

private lemma bDivisibility {A B : ℤ} (hPBound : 5 ≤ p) (hpD : (p : ℤ) ∣ negCubicDiscr A B)
    (hCoeffMemComap : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have realInProof_45 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have h := dvd_sub hpD (dvd_mul_of_dvd_right (dvd_pow hCoeffMemComap three_ne_zero) 4)
  rw [show negCubicDiscr A B - 4 * A ^ 3 = 3 ^ 3 * B ^ 2 by unfold negCubicDiscr; ring] at h
  rcases realInProof_45.dvd_or_dvd h with h | h
  · have := Int.le_of_dvd (by norm_num) (realInProof_45.dvd_of_dvd_pow h)
    omega
  · exact realInProof_45.dvd_of_dvd_pow h

theorem primePadicValuation : PrimeConditionCondition_21 := by
  intro h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ p hp hPBound P Q hP hQ
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValuationIff] at hP hQ ⊢
    exact h0 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padicValuationEqOne hPBound)
      (padicValuationEqOne_2 hPBound) (padicValuationLeOne A)
      (padicValuationLeOne B) P Q hP hQ
  · intro A B hD p hp hPBound _ hCoeffMemComap P
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValuationIff]
    refine h1 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padicValuationEqOne hPBound)
      (padicValuationEqOne_2 hPBound) (padicValuationEqOne_3 hCoeffMemComap)
      (padicValuationLeOne B) (padicValInt p (negCubicDiscr A B)) ?_ P
    have hcast : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = ((negCubicDiscr A B : ℤ) : ℚ) := by
      simp [negCubicDiscr]
    rw [hcast, padicValuationEqExp hD]
  · intro A B _ p hp hPBound hpD hCoeffMemComap hred P
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValuationIff]
    refine h2 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padicValuationEqOne hPBound)
      (padicValuationEqOne_2 hPBound) ((padicValuationIff_3 A).2 hCoeffMemComap)
      ((padicValuationIff_3 B).2 (bDivisibility hPBound hpD hCoeffMemComap)) ?_ P
    rintro ⟨frameInProof_4, integerInProof_24⟩
    exact hred ⟨(padicValuationIffPow A 4).1 frameInProof_4,
      (padicValuationIffPow B 6).1 integerInProof_24⟩

end Corollaries
