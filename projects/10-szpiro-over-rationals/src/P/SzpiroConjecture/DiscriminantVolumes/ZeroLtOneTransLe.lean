module

public import P.SzpiroConjecture.DiscriminantVolumes.CorollariesCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

open Real

private theorem powDivisibility_53 {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) (hD : (p : ℤ) ∣ negCubicDiscr A B) : (p : ℤ) ^ 2 ∣ negCubicDiscr A B := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hPowEqPowDvdPow_2 : (p : ℤ) ^ 2 ∣ A ^ 3 := (pow_dvd_pow _ (by norm_num)).trans (pow_dvd_pow_of_dvd hA 3)
  have hPowEqBy_180 : (p : ℤ) ∣ 27 * B ^ 2 := by
    have := dvd_sub hD (dvd_mul_of_dvd_right (dvd_pow hA (by norm_num : 3 ≠ 0)) 4)
    simpa [negCubicDiscr] using this
  have hB : (p : ℤ) ∣ B := by
    rcases hpz.dvd_or_dvd hPowEqBy_180 with h | h
    · have memComplSingletonIff_3 : p ∣ 3 ^ 3 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow memComplSingletonIff_3)
      omega
    · exact hpz.dvd_of_dvd_pow h
  exact dvd_add (dvd_mul_of_dvd_right hPowEqPowDvdPow_2 4) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB 2) 27)

private theorem natAbsDivisibility {A B : ℤ} (hD : negCubicDiscr A B ≠ 0) :
    natAbsPrimeFactors_2 A B ∣ (negCubicDiscr A B).natAbs := by
  set N := (negCubicDiscr A B).natAbs
  have hN : N ≠ 0 := Int.natAbs_ne_zero.mpr hD
  calc natAbsPrimeFactors_2 A B ∣ ∏ p ∈ N.primeFactors with 5 ≤ p, p ^ N.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        obtain ⟨⟨hpp, coprimeCard, -⟩, h5⟩ := Finset.mem_filter.mp hp |>.imp_left Nat.mem_primeFactors.mp
        split_ifs with hA
        · have hsq := Int.natAbs_dvd_natAbs.mpr
            (powDivisibility_53 hpp h5 hA (Int.ofNat_dvd_left.mpr coprimeCard))
          rw [Int.natAbs_pow, Int.natAbs_natCast] at hsq
          exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hN).mp hsq)
        · exact dvd_pow_self p (hpp.factorization_pos_of_dvd hN coprimeCard).ne'
    _ ∣ ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ = N := Nat.prod_factorization_pow_eq_self hN

private theorem oneMulAbsOfPos {σ A B : ℤ} {X : ℝ} (hσ : σ = 1 ∨ σ = -1) (hX : 1 ≤ X)
    (hred : PrimeCondition A B) (hpos : 0 < σ * negCubicDiscr A B)
    (hle : ((σ * negCubicDiscr A B : ℤ) : ℝ) ≤ X) (hA : X ^ 2 < ((|A| ^ 3 : ℤ) : ℝ)) :
    PrimeConditionCondition X (X ^ 2) A B := by
  have habs : |negCubicDiscr A B| = σ * negCubicDiscr A B := by
    rcases hσ with rfl | rfl
    · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
    · rw [neg_one_mul] at hpos ⊢; exact abs_of_neg (neg_pos.mp hpos)
  have hDX : ((|negCubicDiscr A B| : ℤ) : ℝ) ≤ X := habs ▸ hle
  have hPowIdentity_333 : X ≤ X ^ 2 := by nlinarith
  have hD0 : negCubicDiscr A B ≠ 0 := by rintro h; simp [h] at hpos
  push_cast at hA
  have hA0Impl : A ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, abs_zero] at hA
    nlinarith
  have hB0 : B ≠ 0 := by
    rintro rfl
    have h4 : |negCubicDiscr A 0| = 4 * |A| ^ 3 := by simp [negCubicDiscr, abs_mul, abs_pow]
    rw [h4] at hDX
    push_cast at hDX
    nlinarith [pow_nonneg (abs_nonneg (A : ℝ)) 3]
  refine ⟨hred, hA0Impl, hB0, hD0, ?_, ?_⟩
  · have h1 : natAbsPrimeFactors_2 A B ≤ (negCubicDiscr A B).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hD0) (natAbsDivisibility hD0)
    calc (natAbsPrimeFactors_2 A B : ℝ) ≤ ((negCubicDiscr A B).natAbs : ℝ) := by exact_mod_cast h1
      _ = ((|negCubicDiscr A B| : ℤ) : ℝ) := by rw [Nat.cast_natAbs]
      _ ≤ X := hDX
  · calc X ^ 2 ≤ |(A : ℝ)| ^ 3 := hA.le
      _ = ((A.natAbs ^ 3 : ℕ) : ℝ) := by push_cast [Nat.cast_natAbs]; rfl
      _ ≤ integralExistsLift A B := by exact_mod_cast le_max_left _ _

theorem zeroLtOneTransLe_3 : CardConditionCondition_30 := by
  intro C hC σ hσ n X hX S hS
  have hClosedBallMembership : 0 < X := zero_lt_one.trans_le hX
  have hbound := hC n X (X ^ 2) hX (one_le_pow₀ hX) S fun q hq =>
    oneMulAbsOfPos hσ hX (hS q hq).1 (hS q hq).2.1 (hS q hq).2.2.1 (hS q hq).2.2.2
  calc (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (X ^ 2) ^ (-(1 : ℝ) / 6) := hbound
    _ = C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
      rw [mul_assoc, ← rpow_natCast X 2, ← rpow_mul hClosedBallMembership.le, ← rpow_add hClosedBallMembership]
      congr 2
      push_cast
      ring

end Corollaries.ConductorCountBounds
