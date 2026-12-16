module

public import P.SzpiroConjecture.ConductorCounting.CardConditionCondition

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConductorCountBounds

private theorem powIdentity_195 (d : ℤ) (A B : ℤ) :
    negCubicDiscr (d ^ 4 * A) (d ^ 6 * B) = d ^ 12 * negCubicDiscr A B := by
  unfold negCubicDiscr; ring

private theorem unfoldAbsurdLe {p : ℕ} {A B : ℤ} (h : corollariesInProof_14 p A B ≠ 0) :
    5 ≤ p ∧ (p : ℤ) ∣ negCubicDiscr A B := by
  unfold corollariesInProof_14 at h
  split_ifs at h with h₁ h₂ <;> first | exact absurd rfl h | exact ⟨not_lt.mp h₁, h₂⟩

private theorem valueNeZero_486 {p : ℕ} {A B : ℤ} (hp : 5 ≤ p)
    (hd : (p : ℤ) ∣ negCubicDiscr A B) : corollariesInProof_14 p A B ≠ 0 := by
  unfold corollariesInProof_14
  split_ifs <;> omega

private theorem primeFactorsBound (hI : NatAbsPrimeCondition) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : negCubicDiscr A' B' ≠ 0) :
    (natAbsPrimeFactors_2 ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')).primeFactors.card ≤
      (d * natAbsPrimeFactors_2 A' B').primeFactors.card := by
  have hFactorialIdentity : negCubicDiscr ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [powIdentity_195]; exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by omega))) hD
  have hN : natAbsPrimeFactors_2 A' B' ≠ 0 := by
    intro h
    have := (hI A' B' hD).1
    rw [h, zero_mul] at this
    exact hD (Int.natAbs_eq_zero.mp this.symm)
  apply Finset.card_le_card
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hfac : corollariesInProof_14 p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [← ((hI _ _ hFactorialIdentity).2 p hpp).2.2.1]
    exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  obtain ⟨h5, hdvd⟩ := unfoldAbsurdLe hfac
  rw [powIdentity_195] at hdvd
  refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, mul_ne_zero (by omega) hN⟩
  rcases (Nat.prime_iff_prime_int.mp hpp).dvd_or_dvd hdvd with h | h
  · exact dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hpp).dvd_of_dvd_pow h)) _
  · refine dvd_mul_of_dvd_right (Nat.dvd_of_factorization_pos ?_) _
    rw [((hI A' B' hD).2 p hpp).2.2.1]
    exact valueNeZero_486 h5 h

theorem hDPowIdentity_3 : CorollariesConductorCountCondition_13 := by
  intro hS hT hI f X Y hX hY A B ⟨hD, n, hSqrtBound_2, hLtInProof_10, hle⟩
  obtain ⟨d, A', B', hd, rfl, rfl, hred⟩ := hS A B hD
  have hD' : negCubicDiscr A' B' ≠ 0 := by
    rw [powIdentity_195] at hD; exact right_ne_zero_of_mul hD
  have hn : 1 ≤ n := by exact_mod_cast (hY.trans_lt hSqrtBound_2).le
  obtain ⟨hdvd, evalEqNatDegree⟩ := hT f d A' B' hd hred hD' n hn hLtInProof_10
  obtain ⟨hNLeJ, -⟩ := hI A' B' hD'
  set N := natAbsPrimeFactors_2 A' B'
  set J := natAbsInProof_6 A' B'
  have hJImpl : 0 < J := Nat.pos_of_ne_zero fun h => hD' <| Int.natAbs_eq_zero.mp <| by
    rw [← hNLeJ, h, mul_zero]
  have habs : ((|negCubicDiscr ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')| : ℤ) : ℝ) =
      (d : ℝ) ^ 12 * N * J := by
    rw [powIdentity_195, abs_mul, abs_pow, Nat.abs_cast, ← Int.natCast_natAbs, ← hNLeJ]
    push_cast; ring
  refine ⟨d, A', B', hd, rfl, rfl, hred, hD', ?_, ?_, primeFactorsBound hI hd hD'⟩
  · have hJX : (d : ℝ) ^ 12 * N * J ≤ X * J := by
      rw [← habs, mul_comm X]
      exact hle.trans (mul_le_mul_of_nonneg_right evalEqNatDegree (by linarith))
    exact le_of_mul_le_mul_right hJX (by exact_mod_cast hJImpl)
  · have := Nat.le_of_dvd (by positivity) hdvd
    calc Y < n := hSqrtBound_2
      _ ≤ 36 * (d : ℝ) * (J : ℝ) ^ 3 := by exact_mod_cast this

end Corollaries.ConductorCount
