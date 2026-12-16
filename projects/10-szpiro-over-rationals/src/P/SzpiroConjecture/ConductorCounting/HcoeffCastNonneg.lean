module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition2

@[expose] public section

namespace Corollaries.ConductorCount

open Real

private theorem oneIdentity_141 (f : ℕ → ℤ → ℤ → ℕ) : rangeFactorizationProd f 1 = 1 := by
  simp [rangeFactorizationProd, rangeInProof_10, factorizationProd, factorizationProd_2]

private theorem powBoundInProof_1791 {q : ℝ} (hq : 1 ≤ q) (h : 5 ≤ q ^ 36) :
    6 / 5 ≤ q ^ 5 := by
  by_contra! hlt
  have hq0Impl : 0 ≤ q := zero_le_one.trans hq
  have hPowEqLeSelfPow_4 : q ≤ 6 / 5 := (le_self_pow₀ hq (by norm_num)).trans hlt.le
  have : q ^ 36 ≤ (6 / 5) ^ 7 * (6 / 5) :=
    calc q ^ 36 = (q ^ 5) ^ 7 * q := by ring
      _ ≤ (6 / 5) ^ 7 * (6 / 5) := by gcongr
  norm_num at this
  linarith

private theorem rangeBound_92 {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 5 / 6) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 6 := by
  have hr : r < 1 := by linarith
  calc ∑ j ∈ Finset.range n, r ^ j ≤ ∑' j, r ^ j :=
        Summable.sum_le_tsum _ (fun j _ => pow_nonneg h0 j) (summable_geometric_of_lt_one h0 hr)
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one h0 hr
    _ ≤ 6 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

theorem hcoeffCastNonneg : PrimeConditionCondition_33 := by
  intro hcoeff hcoeffHPBound f p hp hPBound
  obtain ⟨hc1, hTotalDegreeLePow⟩ := hcoeff f p hp hPBound
  obtain ⟨hd, hsum, -⟩ := hcoeffHPBound p hPBound
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine ⟨?_, fun E => ?_⟩
  · rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, oneIdentity_141,
      hc1, hTotalDegreeLePow]
    convert hsum using 1
    ring
  set q : ℝ := (p : ℝ) ^ ((1 : ℝ) / 36)
  have hq1Impl : 1 ≤ q := one_le_rpow (by exact_mod_cast hp.one_lt.le) (by norm_num)
  have hq0Impl : 0 < q := zero_lt_one.trans_le hq1Impl
  have hPowEqPowLeOfLeOne_3 (n : ℕ) : (p : ℝ) ^ ((1 : ℝ) / 36 * n) = q ^ n := rpow_mul_natCast hp0 _ n
  have hpq : (p : ℝ) = q ^ 36 := by rw [← hPowEqPowLeOfLeOne_3]; norm_num
  have finrankInProof_23 (e : ℕ) : ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) = q ^ e := (rpow_pow_comm hp0 _ e).symm
  have evalEqNatDegree (k : ℕ) : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) = (q ^ 30) ^ k := by
    rw [← rpow_pow_comm hp0, ← hPowEqPowLeOfLeOne_3]
    norm_num
  have hfinalImpl : (p : ℝ) ^ (-(13 : ℝ) / 12) = (q ^ 39)⁻¹ := by
    rw [← hPowEqPowLeOfLeOne_3, ← rpow_neg hp0]
    norm_num
  have hr0 : 0 ≤ (q ^ 5)⁻¹ := by positivity
  have hr1 : (q ^ 5)⁻¹ ≤ 5 / 6 :=
    calc (q ^ 5)⁻¹ ≤ (6 / 5)⁻¹ :=
          inv_anti₀ (by norm_num) (powBoundInProof_1791 hq1Impl (by rw [← hpq]; exact_mod_cast hPBound))
      _ = 5 / 6 := by norm_num
  have hzeroImpl : |rangeFactorizationProd f (p ^ 0)| * q ^ 0 = 1 := by simp [oneIdentity_141]
  have honeImpl : |rangeFactorizationProd f (p ^ (0 + 1))| * q ^ (0 + 1) ≤ (q ^ 39)⁻¹ := by
    rw [zero_add, pow_one, pow_one, hc1, hpq, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    calc 1 / (q ^ 36) ^ 2 * q = (q ^ 39 * q ^ 32)⁻¹ := by field_simp
      _ ≤ (q ^ 39)⁻¹ :=
        inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq1Impl))
  have htwo : |rangeFactorizationProd f (p ^ (0 + 1 + 1))| * q ^ (0 + 1 + 1) = 0 := by
    have h := hTotalDegreeLePow 0
    simp only [corollariesConductorCount_6, ↓reduceIte, zero_mul] at h
    simp [h]
  have htermImpl (j : ℕ) : |rangeFactorizationProd f (p ^ (j + 1 + 1 + 1))| * q ^ (j + 1 + 1 + 1) ≤
      3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j := by
    obtain ⟨hd0Impl, hd1Impl⟩ := hd (j + 1)
    rw [hpq] at hd1Impl
    rw [hTotalDegreeLePow, evalEqNatDegree, abs_of_nonneg (mul_nonneg hd0Impl (pow_nonneg (pow_nonneg hq0Impl.le _) _))]
    calc corollariesConductorCount_6 p (j + 1) * (q ^ 30) ^ (j + 1) * q ^ (j + 1 + 1 + 1)
        ≤ 3 / (q ^ 36) ^ (j + 1 + 1) * (q ^ 30) ^ (j + 1) * q ^ (j + 1 + 1 + 1) := by gcongr
      _ = 3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j := by rw [inv_pow]; field_simp; ring
  have htail : ∑ j ∈ Finset.range E, |rangeFactorizationProd f (p ^ (j + 1 + 1 + 1))| * q ^ (j + 1 + 1 + 1) ≤
      18 * (q ^ 39)⁻¹ :=
    calc _ ≤ ∑ j ∈ Finset.range E, 3 * (q ^ 39)⁻¹ * (q ^ 5)⁻¹ ^ j :=
          Finset.sum_le_sum fun j _ => htermImpl j
      _ = 3 * (q ^ 39)⁻¹ * ∑ j ∈ Finset.range E, (q ^ 5)⁻¹ ^ j := by rw [Finset.mul_sum]
      _ ≤ 3 * (q ^ 39)⁻¹ * 6 := by gcongr; exact rangeBound_92 hr0 hr1 E
      _ = 18 * (q ^ 39)⁻¹ := by ring
  rw [hfinalImpl]
  simp_rw [finrankInProof_23]
  calc ∑ e ∈ Finset.range E, |rangeFactorizationProd f (p ^ e)| * q ^ e
      ≤ ∑ e ∈ Finset.range (E + 1 + 1 + 1), |rangeFactorizationProd f (p ^ e)| * q ^ e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          fun e _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hq0Impl.le e)
    _ ≤ 18 * (q ^ 39)⁻¹ + 0 + (q ^ 39)⁻¹ + 1 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        exact add_le_add (add_le_add (add_le_add htail htwo.le) honeImpl) hzeroImpl.le
    _ ≤ 1 + 20 * (q ^ 39)⁻¹ := by
        have : 0 ≤ (q ^ 39)⁻¹ := by positivity
        linarith

end Corollaries.ConductorCount
