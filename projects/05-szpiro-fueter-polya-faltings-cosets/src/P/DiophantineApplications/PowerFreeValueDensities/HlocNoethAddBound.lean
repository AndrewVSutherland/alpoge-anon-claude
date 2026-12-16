module

public import P.DiophantineApplications.PowerFreeValueDensities.PowerFreeShortIntervalBound

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset

private lemma addBound_604 (d H b : ℕ) : 18 * (d + 1) * (b + 1) ≤ corollariesUpdateCondition_17 d H b :=
  Nat.le_add_left _ _

private lemma addBound_624 (d H b : ℕ) :
    corollariesUpdateCondition_3 d H + d ≤ corollariesUpdateCondition_17 d H b := by
  unfold corollariesUpdateCondition_17
  have : d ≤ 18 * (d + 1) * (b + 1) := by nlinarith
  omega

private lemma powLeL_3 (K : ℕ → ℕ → ℕ → ℕ) {d H k a b N L : ℕ}
    (hN : powerFreeShortIntervalThreshold K d H k a b ≤ N) (hNlt : N ≤ L ^ (a + 1)) :
    3 * (b + 1) * 4 ^ (k * corollariesUpdateCondition_17 d H b) ≤ L := by
  have h : (3 * (b + 1) * 4 ^ (k * corollariesUpdateCondition_17 d H b)) ^ (a + 1) ≤ L ^ (a + 1) :=
    le_trans (le_trans (Nat.le_add_left _ _) hN) hNlt
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero a)).1 h

open scoped Classical in
theorem hlocNoethAddBound : CorollariesUpdateConditionCondition_12 := by
  intro argumentInProof_9 tailInProof_9 hSqImpl K hK f hf H hH k hk a b N L hN hNlt hlocNoeth
  have hzzImpl := addBound_624 f.natDegree H b
  have hNatDegreeEqBy_10 := addBound_604 f.natDegree H b
  have hper := powLeL_3 K hN hNlt
  obtain ⟨idealInProof_78, idealInProof_80⟩ := argumentInProof_9 f hf H hH k hk (corollariesUpdateCondition_17 f.natDegree H b) hzzImpl
  have hAddOrderOfEqN := hSqImpl K hK f hf H hH a b N L (le_trans (Nat.le_add_right _ _) hN) hNlt hlocNoeth
  have hE := abs_le.1 (tailInProof_9 f k (corollariesUpdateCondition_17 f.natDegree H b) N L)
  set z := corollariesUpdateCondition_17 f.natDegree H b with hz
  set d := f.natDegree with hd
  set P : ℝ := ∏ p ∈ (range (z + 1)).filter Nat.Prime,
    (1 - (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k) with hP
  set c := powerFreeDensity f k with hc
  have pointInProof_17 : (powerFreeCountIoc f k N L : ℝ) ≤
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) := by
    unfold powerFreeCountIoc
    refine Nat.cast_le.2 (card_le_card fun m hm => ?_)
    simp only [mem_filter] at hm ⊢
    exact ⟨hm.1, fun p hp => hm.2.2 p hp.2⟩
  have encodeInProof_10 : (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) ≤ (powerFreeCountIoc f k N L : ℝ) +
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) := by
    suffices key : #{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} ≤ #{m ∈ Ioc (N : ℤ) (N + L) | IsPowerFree k (f.eval m)} +
        #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} by
      unfold powerFreeCountIoc
      exact_mod_cast key
    refine le_trans (card_le_card fun m hm => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hm ⊢
    obtain ⟨hmI, realInProof_59⟩ := hm
    by_cases hpf : IsPowerFree k (f.eval m)
    · exact Or.inl ⟨hmI, hpf⟩
    · refine Or.inr ⟨hmI, ?_⟩
      by_cases h0 : f.eval m = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ f.eval m := by
          by_contra hNeInProof
          push Not at hNeInProof
          exact hpf ⟨h0, hNeInProof⟩
        obtain ⟨p, hp, hRangeNotMem⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) hRangeNotMem⟩
        by_contra hpz
        push Not at hpz
        exact realInProof_59 p ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩ hRangeNotMem
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hL0Impl : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hInlLeadIdentity : 3 * ((b : ℝ) + 1) * 4 ^ (k * z) ≤ L := by exact_mod_cast hper
  have h4 : (4 : ℝ) ^ (k * z) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hAddIdentity_260 : 18 * ((d : ℝ) + 1) * ((b : ℝ) + 1) ≤ z := by exact_mod_cast hNatDegreeEqBy_10
  have hzpos : (0 : ℝ) < z := lt_of_lt_of_le (by positivity) hAddIdentity_260
  have hDistStrictBound : (d : ℝ) / z * L ≤ (L : ℝ) / (18 * ((b : ℝ) + 1)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos (by positivity)]
    have : 18 * (d : ℝ) * ((b : ℝ) + 1) ≤ z := by nlinarith
    nlinarith
  have hMulEqMulLeMulOfNonnegRight_28 : (P - c) * L ≤ (d : ℝ) / z * L := mul_le_mul_of_nonneg_right idealInProof_80 hL0Impl
  have hMulEqMulNonneg_74 : 0 ≤ (P - c) * L := mul_nonneg idealInProof_78 hL0Impl
  have e3Impl : (L : ℝ) / (3 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 3 := by
    rw [div_div, mul_comm (3 : ℝ)]
  have hAddIdentity_74 : (L : ℝ) / (18 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 18 := by
    rw [div_div, mul_comm (18 : ℝ)]
  have hLP : (L : ℝ) * P = c * L + (P - c) * L := by ring
  rw [e3Impl] at h4 hAddOrderOfEqN
  rw [hAddIdentity_74] at hDistStrictBound
  rw [abs_le]
  constructor <;> linarith

end Corollaries.PowerFreeValues
