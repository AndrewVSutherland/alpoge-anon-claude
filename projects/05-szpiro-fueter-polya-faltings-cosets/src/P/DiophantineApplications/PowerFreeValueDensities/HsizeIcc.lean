module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Finset

private theorem valueNeZero_334 {n s : ℕ}
    {G : Fin s → MvPolynomial (Fin n) ℤ} (hG : MvPolynomialCastRingHomCondition G) : ∃ i, G i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact not_isUnit_zero (hG 0 fun i => by simp [h i])

private theorem mvPolynomialEqCoeff_30 (P : MvPolynomial (Fin 0) ℤ) (x : Fin 0 → ℤ) :
    MvPolynomial.eval x P = P.coeff 0 := by
  conv_lhs => rw [P.as_sum]
  rw [MvPolynomial.eval_sum]
  have hsub : P.support ⊆ {0} := fun m _ => by
    simp [Subsingleton.elim m 0]
  rw [Finset.sum_subset hsub (fun m _ hm => by simp_all)]
  simp

private theorem pEqZero_49 (P : MvPolynomial (Fin 0) ℤ)
    (h : P.coeff 0 = 0) : P = 0 := by
  ext m
  simp [Subsingleton.elim m 0, h]

private theorem iccEqOne_2 (lo hi : Fin 0 → ℤ) : #(Icc lo hi) = 1 := by
  simp [Pi.card_Icc]

private theorem zLtH {s : ℕ}
    {G : Fin s → MvPolynomial (Fin 0) ℤ} {e H : ℕ} (hG : MvPolynomialCastRingHomCondition G)
    (hsize : ∀ i, HasDegreeCoeffBound e H (G i)) {z : ℕ} {lo hi : Fin 0 → ℤ}
    (hc : iccPrime G z lo hi ≠ 0) : z < H := by
  classical
  obtain ⟨i, hi0Impl⟩ := valueNeZero_334 hG
  unfold iccPrime at hc
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hc
  obtain ⟨-, p, hp, hPowEqPolynomial_2, hdvd⟩ := Finset.mem_filter.mp hx
  have hc0 : (G i).coeff 0 ≠ 0 := fun h => hi0Impl (pEqZero_49 _ h)
  have hpc : (p : ℤ) ∣ (G i).coeff 0 := by simpa [mvPolynomialEqCoeff_30] using hdvd i
  have hle : p ≤ ((G i).coeff 0).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) (Int.natCast_dvd.mp hpc)
  have hH : ((G i).coeff 0).natAbs ≤ H := by
    have := (hsize i).2 0
    rw [Int.abs_eq_natAbs] at this
    omega
  omega

theorem hsizeIcc : CorollariesUpdateConditionCondition_17 := by
  intro s G e H hG hsize a z hz X _ lo hi _
  have hB : #(Icc lo hi) = 1 := iccEqOne_2 lo hi
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz
  have hconst : corollariesUpdateCondition_10 0 s e H a = H := rfl
  rw [hB, hconst]
  have hle : iccPrime G z lo hi ≤ 1 := by
    classical
    calc iccPrime G z lo hi ≤ #(Icc lo hi) := by
          unfold iccPrime
          convert Finset.card_filter_le _ _
      _ = 1 := hB
  rcases Nat.eq_zero_or_pos (iccPrime G z lo hi) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, Nat.cast_one, mul_one]
    positivity
  · have hHsizeIdentity_2 : z < H := zLtH hG hsize hpos.ne'
    have h1 : (iccPrime G z lo hi : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : (1 : ℝ) ≤ (H : ℝ) / z := by
      rw [le_div_iff₀ hzpos, one_mul]
      exact_mod_cast hHsizeIdentity_2.le
    simpa using h1.trans h2

end Corollaries.PowerFreeValues
