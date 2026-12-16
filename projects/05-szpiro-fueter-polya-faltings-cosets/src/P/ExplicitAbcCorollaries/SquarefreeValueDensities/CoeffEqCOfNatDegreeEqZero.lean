module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CorollariesCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries

namespace CastRingHomSeparableCondition_32

open Polynomial ArithmeticFunction

open scoped Classical in
theorem primeConditionIdentity (c : ℤ) (k X : ℕ) : powerFreeCount (C c) k X = if IsPowerFree k c then X else 0 := by
  unfold powerFreeCount
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem unfoldEvalCEq (c : ℤ) (n : ℕ) : rootCountMod (C c) n = if (n : ℤ) ∣ c then n else 0 := by
  unfold rootCountMod
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem moebiusEqIcc (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) (d : ℕ) :
    (moebius d : ℝ) * rootCountMod (C c) (d ^ k) / (d : ℝ) ^ k =
      if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0 := by
  rw [unfoldEvalCEq]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hdk : ((d : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
  by_cases hdivImpl : ((d : ℕ) : ℤ) ^ k ∣ c
  · have hle : d ≤ c.natAbs := by
      have h1 : d ^ k ∣ c.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hdivImpl
        simpa [Int.natAbs_pow] using this
      exact (Nat.le_self_pow (by omega) d).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) h1)
    have hmem : d ∈ Finset.Icc 1 c.natAbs := Finset.mem_Icc.mpr ⟨hd, hle⟩
    have hcast : (((d ^ k : ℕ) : ℤ)) ∣ c := by exact_mod_cast hdivImpl
    simp only [hcast, hmem, hdivImpl, and_self, ↓reduceIte]
    push_cast
    field_simp
  · simp [hdivImpl]

open scoped Classical in
theorem primeConditionIdentity_2 (hM : NatAbsIccCondition) (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    powerFreeDensity (C c) k = if IsPowerFree k c then 1 else 0 := by
  classical
  unfold powerFreeDensity
  simp_rw [moebiusEqIcc c hc k hk]
  rw [tsum_eq_sum (s := Finset.Icc 1 c.natAbs) (fun d hd => by simp [hd])]
  have key := hM k c c.natAbs hk hc le_rfl
  rw [Finset.sum_filter] at key
  have hsum : ∑ d ∈ Finset.Icc 1 c.natAbs,
      (if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0) =
      ((∑ d ∈ Finset.Icc 1 c.natAbs, if ((d : ℕ) : ℤ) ^ k ∣ c then moebius d else 0 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl (fun d hd => ?_)
    simp only [hd, true_and]
  rw [hsum, key]
  split_ifs <;> simp

end CastRingHomSeparableCondition_32

open Polynomial CastRingHomSeparableCondition_32 in
theorem coeffEqCOfNatDegreeEqZero (hM : NatAbsIccCondition) : CastRingHomSeparableCondition_32 := by
  intro f hsep hdegImpl k hk X
  have hf : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hdegImpl
  set c := f.coeff 0
  have hc : c ≠ 0 := by
    intro h0
    rw [hf, h0, map_zero, Polynomial.map_zero] at hsep
    exact not_separable_zero hsep
  rw [hf, primeConditionIdentity, primeConditionIdentity_2 hM c hc k (by omega)]
  split_ifs <;> simp

end Arithmetic.PolynomialAbcCorollaries
