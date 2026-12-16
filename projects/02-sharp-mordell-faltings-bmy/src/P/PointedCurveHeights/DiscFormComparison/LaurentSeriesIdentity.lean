import P.PointedCurveHeights.DiscFormComparison.BaseChange

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic.MilnorWood.DiscFormComparison.SubalgebraAbsoluteValueCondition.DerivationMvPolynomialCondition_2
open GenusImpl

section Ring

variable {R : Type} [CommRing R]

private theorem laurentSeriesEqCoeff (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private theorem laurentSeriesEqSingle (k : ℤ) (c : R) :
    LaurentSeries.derivative R (single k c) = single (k - 1) ((k : R) * c) := by
  ext n
  rw [laurentSeriesEqCoeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h
    simp
  · rw [if_neg h, if_neg (by omega), mul_zero]

private theorem laurentSeriesIdentity_4 (k : ℤ) (c : R) (g : R⸨X⸩) :
    LaurentSeries.derivative R (single k c * g) =
      single (k - 1) ((k : R) * c) * g + single k c * LaurentSeries.derivative R g := by
  ext n
  rw [HahnSeries.coeff_add, laurentSeriesEqCoeff, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, laurentSeriesEqCoeff, show n - (k - 1) = n + 1 - k by ring,
    show n - k + 1 = n + 1 - k by ring]
  push_cast
  ring

private theorem laurentSeriesEqHahnSeries_3 (F : PowerSeries R) :
    LaurentSeries.derivative R (HahnSeries.ofPowerSeries ℤ R F) = HahnSeries.ofPowerSeries ℤ R (PowerSeries.derivative (R := R) F) := by
  ext n
  rw [laurentSeriesEqCoeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_trichotomy n (-1) with h | h | h
  · rw [if_pos (by omega), if_pos (by omega), mul_zero]
  · subst h
    simp
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    rw [if_neg (by omega), if_neg (by omega), PowerSeries.coeff_derivative,
      show ((k : ℤ) + 1).natAbs = k + 1 by omega, Int.natAbs_natCast]
    push_cast
    ring

private theorem fEqSingle (f : R⸨X⸩) :
    f = single f.order 1 * HahnSeries.ofPowerSeries ℤ R f.powerSeriesPart := by
  rw [LaurentSeries.ofPowerSeries_powerSeriesPart, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem laurentSeriesIdentity (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) = LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  obtain ⟨a, F, rfl⟩ : ∃ (a : ℤ) (F : PowerSeries R), f = single a 1 * HahnSeries.ofPowerSeries ℤ R F := ⟨_, _, fEqSingle f⟩
  obtain ⟨b, G, rfl⟩ : ∃ (b : ℤ) (G : PowerSeries R), g = single b 1 * HahnSeries.ofPowerSeries ℤ R G := ⟨_, _, fEqSingle g⟩
  have hab : (single a (1 : R) : R⸨X⸩) * single b 1 = single (a + b) 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
  have hsum : (single (a + b - 1) (((a + b : ℤ) : R) * 1) : R⸨X⸩) =
      single (a - 1) ((a : R) * 1) * single b 1 + single a 1 * single (b - 1) ((b : R) * 1) := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, show a - 1 + b = a + b - 1 by ring,
      show a + (b - 1) = a + b - 1 by ring, ← HahnSeries.single_add]
    congr 1
    push_cast
    ring
  have hprodImpl : single a (1 : R) * HahnSeries.ofPowerSeries ℤ R F * (single b 1 * HahnSeries.ofPowerSeries ℤ R G) =
      single (a + b) 1 * HahnSeries.ofPowerSeries ℤ R (F * G) := by
    rw [← hab, map_mul]
    ring
  rw [hprodImpl, laurentSeriesIdentity_4, laurentSeriesIdentity_4, laurentSeriesIdentity_4, laurentSeriesEqHahnSeries_3, laurentSeriesEqHahnSeries_3,
    laurentSeriesEqHahnSeries_3, Derivation.leibniz, hsum, ← hab, smul_eq_mul, smul_eq_mul, map_add,
    map_mul (HahnSeries.ofPowerSeries ℤ R), map_mul (HahnSeries.ofPowerSeries ℤ R),
    map_mul (HahnSeries.ofPowerSeries ℤ R)]
  ring

end Ring

section Field

variable {E : Type} [Field E]

private theorem coeffEqZero_10 {a b : ℤ} {x y : E⸨X⸩} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) : ∀ m < a + b, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ijImpl hij => ?_
  rw [Finset.mem_addAntidiagonal] at hij
  obtain ⟨hi, hj, hs⟩ := hij
  have ha : a ≤ ijImpl.1 := by
    by_contra h
    exact (HahnSeries.mem_support _ _).1 hi (hx _ (by omega))
  have hb : b ≤ ijImpl.2 := by
    by_contra h
    exact (HahnSeries.mem_support _ _).1 hj (hy _ (by omega))
  omega

private theorem laurentSeriesEqZero {y : E⸨X⸩} (hy : ∀ m < 0, y.coeff m = 0) :
    ∀ m < 0, (LaurentSeries.derivative E y).coeff m = 0 := by
  intro m hm
  rw [laurentSeriesEqCoeff]
  rcases (show m + 1 < 0 ∨ m + 1 = 0 by omega) with h | h
  · rw [hy _ h, mul_zero]
  · rw [h]
    simp

private def polynomialMvPolynomial_2 (Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (y : E⸨X⸩) : E⸨X⸩ :=
  LaurentSeries.derivative E (Φ y) - Φ (LaurentSeries.derivative E y) * LaurentSeries.derivative E (Φ (single 1 1))

variable {Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩}

private theorem addIdentity_232 (x y : E⸨X⸩) : polynomialMvPolynomial_2 Φ (x + y) = polynomialMvPolynomial_2 Φ x + polynomialMvPolynomial_2 Φ y := by
  simp only [polynomialMvPolynomial_2, map_add]
  ring

private theorem sumIdentity_221 {ι : Type} (s : Finset ι) (t : ι → E⸨X⸩) :
    polynomialMvPolynomial_2 Φ (∑ i ∈ s, t i) = ∑ i ∈ s, polynomialMvPolynomial_2 Φ (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomialMvPolynomial_2]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, addIdentity_232, ih]

private theorem valuationLtOne_35 (x y : E⸨X⸩) : polynomialMvPolynomial_2 Φ (x * y) = Φ x * polynomialMvPolynomial_2 Φ y + Φ y * polynomialMvPolynomial_2 Φ x := by
  simp only [polynomialMvPolynomial_2, map_mul, laurentSeriesIdentity, map_add]
  ring

private theorem singleEqZero_3 (c : E) : polynomialMvPolynomial_2 Φ (single 0 c) = 0 := by
  rw [polynomialMvPolynomial_2, laurentSeriesEqSingle, ← algebraMapEqHahnSeries, AlgEquiv.commutes, algebraMapEqHahnSeries,
    laurentSeriesEqSingle]
  simp

private theorem singleEqZero_4 : polynomialMvPolynomial_2 Φ (single 1 1) = 0 := by
  rw [polynomialMvPolynomial_2, laurentSeriesEqSingle]
  simp

private theorem singleEqZero_6 (k : ℕ) : polynomialMvPolynomial_2 Φ (single (k : ℤ) 1) = 0 := by
  induction k with
  | zero => exact singleEqZero_3 1
  | succ k ih =>
    rw [show (single ((k + 1 : ℕ) : ℤ) (1 : E) : E⸨X⸩) = single (k : ℤ) 1 * single 1 1 by
      rw [HahnSeries.single_mul_single, mul_one]; push_cast; rfl, valuationLtOne_35, ih, singleEqZero_4]
    simp

private theorem singleEqZero_7 (k : ℤ) (c : E) : polynomialMvPolynomial_2 Φ (single k c) = 0 := by
  have hk : polynomialMvPolynomial_2 Φ (single k 1) = 0 := by
    rcases le_or_gt 0 k with h | h
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact singleEqZero_6 n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      have h1 : (single k (1 : E) : E⸨X⸩) * single (n : ℤ) 1 = single 0 1 := by
        rw [HahnSeries.single_mul_single, mul_one, show k + n = 0 by omega]
      have h2 := congrArg (polynomialMvPolynomial_2 Φ) h1
      rw [valuationLtOne_35, singleEqZero_6, singleEqZero_3, mul_zero, zero_add] at h2
      have hNeInProof : Φ (single (n : ℤ) 1) ≠ 0 := by
        rw [Ne, map_eq_zero_iff Φ Φ.injective]
        exact HahnSeries.single_ne_zero one_ne_zero
      exact (mul_eq_zero.mp h2).resolve_left hNeInProof
  rw [show (single k c : E⸨X⸩) = single 0 c * single k 1 by rw [HahnSeries.single_mul_single, zero_add, mul_one],
    valuationLtOne_35, hk, singleEqZero_3]
  simp

private theorem hEqRange (H : PowerSeries E) (N : ℕ) :
    H = ∑ i ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff i H) * PowerSeries.X ^ i +
      PowerSeries.X ^ N * PowerSeries.mk fun i => PowerSeries.coeff (i + N) H := by
  ext m
  rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, PowerSeries.coeff_mk]
  by_cases hm : m < N
  · rw [if_pos hm, if_neg (by omega), add_zero]
  · rw [if_neg hm, if_pos (by omega), zero_add, Nat.sub_add_cancel (by omega)]

variable {μ : Eˣ}

private theorem coeffEqZero_76 (hΦ : CoeffCondition_4 μ Φ) {n : ℤ} {y : E⸨X⸩} (hy : ∀ m < n, y.coeff m = 0) :
    ∀ m < n, (Φ y).coeff m = 0 :=
  (hΦ n y hy).1

private theorem valueEqZero_1386 (hΦ : CoeffCondition_4 μ Φ) (H : PowerSeries E) : polynomialMvPolynomial_2 Φ (H : E⸨X⸩) = 0 := by
  ext n
  rw [HahnSeries.coeff_zero]
  set N := n.toNat + 1
  set T := PowerSeries.mk fun i => PowerSeries.coeff (i + N) H
  have hsplit := congrArg (fun P : PowerSeries E => (P : E⸨X⸩)) (hEqRange H N)
  simp only [map_add, map_sum, map_mul, map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X] at hsplit
  have hneg : ∀ m < 0, (T : E⸨X⸩).coeff m = 0 := fun m hm => by
    rw [PowerSeries.coeff_coe, if_pos hm]
  have hT : ∀ m < 0, (polynomialMvPolynomial_2 Φ (T : E⸨X⸩)).coeff m = 0 := by
    intro m hm
    have hJImpl : ∀ m < 0, (LaurentSeries.derivative E (Φ (single 1 1))).coeff m = 0 := by
      refine laurentSeriesEqZero fun m hm => coeffEqZero_76 hΦ (n := 1) (fun m hm => ?_) m (by omega)
      rw [HahnSeries.coeff_single, if_neg (by omega)]
    have h1 := laurentSeriesEqZero (coeffEqZero_76 hΦ hneg) m hm
    have h2 := coeffEqZero_10 (coeffEqZero_76 hΦ (laurentSeriesEqZero hneg)) hJImpl m (by omega)
    rw [polynomialMvPolynomial_2, HahnSeries.coeff_sub, h1, h2, sub_zero]
  have hN : ∀ m < (N : ℤ), (Φ (single (N : ℤ) 1)).coeff m = 0 :=
    coeffEqZero_76 hΦ fun m hm => by rw [HahnSeries.coeff_single, if_neg (by omega)]
  have hpowImpl : ∀ k : ℕ, (single (1 : ℤ) (1 : E) : E⸨X⸩) ^ k = single (k : ℤ) 1 := fun k => by
    rw [HahnSeries.single_pow]
    simp
  simp only [hpowImpl] at hsplit
  rw [hsplit, addIdentity_232, sumIdentity_221, Finset.sum_eq_zero fun i _ => ?_, zero_add]
  · rw [valuationLtOne_35, singleEqZero_7, mul_zero, add_zero]
    exact coeffEqZero_10 hN hT n (by omega)
  · rw [HahnSeries.C_apply, HahnSeries.single_mul_single, singleEqZero_7]

theorem laurentSeriesIdentity_3 {E : Type} [Field E] {μ : Eˣ} {Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩}
    (hΦ : CoeffCondition_4 μ Φ) (y : E⸨X⸩) : LaurentSeries.derivative E (Φ y) =
      Φ (LaurentSeries.derivative E y) * LaurentSeries.derivative E (Φ (single 1 1)) := by
  have h : polynomialMvPolynomial_2 Φ y = 0 := by
    rw [fEqSingle y, valuationLtOne_35, valueEqZero_1386 hΦ, singleEqZero_7]
    simp
  exact sub_eq_zero.mp h

end Field

end Arithmetic.MilnorWood.DiscFormComparison.SubalgebraAbsoluteValueCondition.DerivationMvPolynomialCondition_2
