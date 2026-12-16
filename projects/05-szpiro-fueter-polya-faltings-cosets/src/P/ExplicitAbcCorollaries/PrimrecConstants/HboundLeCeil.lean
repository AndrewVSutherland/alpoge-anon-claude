module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

public section

namespace Corollaries

open Finset

private noncomputable def primeFactorsInProof_3 (n : ℕ) : ℝ := ∑ l ∈ n.primeFactors, (l : ℝ)⁻¹

private lemma iccLeSub (N : ℕ) :
    ∑ l ∈ Ioc 1 (N + 1), ((l : ℝ) ^ 2)⁻¹ ≤ 2 / 3 - 2 / (2 * N + 3) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_Ioc_succ_top (by omega)]
    have key : (((N + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 / (2 * N + 3) - 2 / (2 * (N + 1 : ℕ) + 3) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma iccBound_8 (N : ℕ) : ∑ l ∈ Ioc 1 N, ((l : ℝ) ^ 2)⁻¹ ≤ 2 / 3 := by
  rcases N with _ | N
  · norm_num
  · exact (iccLeSub N).trans (by linarith [show (0 : ℝ) ≤ 2 / (2 * N + 3) by positivity])

private lemma iocLeMul_2 (N : ℕ) :
    ∑ n ∈ Ioc 0 N, primeFactorsInProof_3 n ≤ 2 / 3 * N := by
  classical
  have hsum : ∀ n ∈ Ioc 0 N, primeFactorsInProof_3 n =
      ∑ l ∈ Ioc 1 N, if l.Prime ∧ l ∣ n then (l : ℝ)⁻¹ else 0 := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [primeFactorsInProof_3, ← sum_filter]
    congr 1
    ext l
    simp only [mem_filter, mem_Ioc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hl, hln, -⟩
      exact ⟨⟨hl.one_lt, (Nat.le_of_dvd hn.1 hln).trans hn.2⟩, hl, hln⟩
    · rintro ⟨-, hl, hln⟩
      exact ⟨hl, hln, hn.1.ne'⟩
  rw [sum_congr rfl hsum, sum_comm]
  calc ∑ l ∈ Ioc 1 N, ∑ n ∈ Ioc 0 N, (if l.Prime ∧ l ∣ n then (l : ℝ)⁻¹ else 0)
      ≤ ∑ l ∈ Ioc 1 N, (N : ℝ) * ((l : ℝ) ^ 2)⁻¹ := by
        refine sum_le_sum fun l _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hcard : #{n ∈ Ioc 0 N | l.Prime ∧ l ∣ n} ≤ N / l := by
          rw [← Nat.Ioc_filter_dvd_card_eq_div]
          exact card_le_card fun n hn => by
            simp only [mem_filter] at hn ⊢
            exact ⟨hn.1, hn.2.2⟩
        calc (#{n ∈ Ioc 0 N | l.Prime ∧ l ∣ n} : ℝ) * (l : ℝ)⁻¹
            ≤ ((N / l : ℕ) : ℝ) * (l : ℝ)⁻¹ := by gcongr
          _ ≤ (N / l : ℝ) * (l : ℝ)⁻¹ := by gcongr; exact Nat.cast_div_le
          _ = N * ((l : ℝ) ^ 2)⁻¹ := by ring
    _ = N * ∑ l ∈ Ioc 1 N, ((l : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
    _ ≤ N * (2 / 3) := by gcongr; exact iccBound_8 N
    _ = 2 / 3 * N := by ring

private lemma pDvdPow_2 {a n p : ℕ} (ha : 1 ≤ a) (hn : n ≠ 0)
    (hp : p ∣ a ^ n - 1) (hordImpl : orderOf (a : ZMod p) ≠ n) :
    ∃ l ∈ n.primeFactors, p ∣ a ^ (n / l) - 1 := by
  have hcast (k : ℕ) : p ∣ a ^ k - 1 ↔ orderOf (a : ZMod p) ∣ k := by
    rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub (Nat.one_le_pow _ _ ha), sub_eq_zero]
    push_cast
    rfl
  obtain ⟨k, hk⟩ := (hcast n).1 hp
  have hk1Impl : k ≠ 1 := by
    rintro rfl
    exact hordImpl (by rw [hk, mul_one])
  obtain ⟨l, hl, j, rfl⟩ := Nat.exists_prime_and_dvd hk1Impl
  refine ⟨l, Nat.mem_primeFactors.2 ⟨hl, ⟨orderOf (a : ZMod p) * j, by rw [hk]; ring⟩, hn⟩, ?_⟩
  rw [hcast, hk, mul_left_comm, Nat.mul_div_cancel_left _ hl.pos]
  exact dvd_mul_right _ _

private lemma mDivisibility_3 (m : ℕ) : primeFactorsFilter m ∣ m :=
  prod_primes_dvd m (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).prime)
    fun _ hp => Nat.dvd_of_mem_primeFactors (mem_filter.1 hp).1

private lemma powLePrimeFactors {a n : ℕ} (ha : 2 ≤ a) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ a ^ n - 1 → ¬p ^ 2 ∣ a ^ n - 1 → orderOf (a : ZMod p) ≠ n) :
    primeFactorsFilter (a ^ n - 1) ≤ a ^ ∑ l ∈ n.primeFactors, n / l := by
  have hpos (l : ℕ) (hl : l ∈ n.primeFactors) : 0 < a ^ (n / l) - 1 := by
    have := Nat.one_lt_pow (Nat.div_pos (Nat.le_of_mem_primeFactors hl)
      (Nat.pos_of_mem_primeFactors hl)).ne' (by omega : 1 < a)
    omega
  calc primeFactorsFilter (a ^ n - 1) ≤ ∏ l ∈ n.primeFactors, (a ^ (n / l) - 1) := by
        refine Nat.le_of_dvd (prod_pos hpos) (prod_primes_dvd _
          (fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).prime) fun p hp => ?_)
        obtain ⟨hp, hp1⟩ := mem_filter.1 hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        have hsq : ¬p ^ 2 ∣ a ^ n - 1 := by
          rw [hpp.pow_dvd_iff_le_factorization (Nat.mem_primeFactors.1 hp).2.2, hp1]
          omega
        obtain ⟨l, hl, hplImpl⟩ :=
          pDvdPow_2 (by omega) hn hdvd (h p hpp hdvd hsq)
        exact hplImpl.trans (dvd_prod_of_mem _ hl)
    _ ≤ ∏ l ∈ n.primeFactors, a ^ (n / l) := prod_le_prod fun _ _ => Nat.sub_le _ _
    _ = a ^ ∑ l ∈ n.primeFactors, n / l := prod_pow_eq_pow_sum _ _ _

private lemma primeEqN {K : ℝ} (hK : CorollariesCondition_45 (1 / 24) K)
    {a n : ℕ} (ha : 2 ≤ a) (hs : primeFactorsInProof_3 n ≤ 5 / 6)
    (hn : 48 * (K * (a : ℝ) ^ 2) ^ 2 < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ ¬p ^ 2 ∣ a ^ n - 1 ∧ orderOf (a : ZMod p) = n := by
  by_contra! h
  set C := (K * (a : ℝ) ^ 2) ^ 2 with hC
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast this
  have ha1Impl : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have ha0 : (0 : ℝ) < a := by linarith
  have hexpImpl : ((∑ l ∈ n.primeFactors, n / l : ℕ) : ℝ) = n * primeFactorsInProof_3 n := by
    rw [primeFactorsInProof_3, mul_sum, Nat.cast_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hl)
      (by exact_mod_cast (Nat.pos_of_mem_primeFactors hl).ne'), div_eq_mul_inv]
  have hu : (primeFactorsFilter (a ^ n - 1) : ℝ) ≤ (a : ℝ) ^ ((n : ℝ) * (5 / 6)) :=
    calc (primeFactorsFilter (a ^ n - 1) : ℝ) ≤ ((a ^ ∑ l ∈ n.primeFactors, n / l : ℕ) : ℝ) := by
          exact_mod_cast powLePrimeFactors ha (by omega) h
      _ = (a : ℝ) ^ ((n : ℝ) * primeFactorsInProof_3 n) := by
          rw [← hexpImpl, Real.rpow_natCast]
          push_cast
          rfl
      _ ≤ (a : ℝ) ^ ((n : ℝ) * (5 / 6)) := Real.rpow_le_rpow_of_exponent_le ha1Impl (by gcongr)
  have hvImpl := hK a n ha hn1
  have hm : ((a ^ n - 1 : ℕ) : ℝ) =
      primeFactorsFilter (a ^ n - 1) * (((a ^ n - 1) / primeFactorsFilter (a ^ n - 1) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (mDivisibility_3 _)]
  have hlowImpl : (a : ℝ) ^ (n : ℝ) ≤ 2 * ((a ^ n - 1 : ℕ) : ℝ) := by
    have h2 : 2 ≤ a ^ n := ha.trans (Nat.le_self_pow (by omega) a)
    rw [Real.rpow_natCast, Nat.cast_sub (by omega)]
    push_cast
    have : (2 : ℝ) ≤ (a : ℝ) ^ n := by exact_mod_cast h2
    linarith
  have hsplit : (a : ℝ) ^ (n : ℝ) =
      (a : ℝ) ^ ((n : ℝ) * (5 / 6)) * (a : ℝ) ^ (2 * (1 / 24) * (n : ℝ)) *
        (a : ℝ) ^ ((n : ℝ) / 12) := by
    rw [← Real.rpow_add ha0, ← Real.rpow_add ha0]
    ring_nf
  have hkeyImpl : (a : ℝ) ^ ((n : ℝ) / 12) ≤ 2 * C := by
    have hmainImpl : (a : ℝ) ^ (n : ℝ) ≤
        2 * ((a : ℝ) ^ ((n : ℝ) * (5 / 6)) * (C * (a : ℝ) ^ (2 * (1 / 24) * (n : ℝ)))) := by
      refine hlowImpl.trans ?_
      rw [hm]
      gcongr
    rw [hsplit] at hmainImpl
    have hpos : 0 < (a : ℝ) ^ ((n : ℝ) * (5 / 6)) * (a : ℝ) ^ (2 * (1 / 24) * (n : ℝ)) := by
      positivity
    nlinarith
  have differentiableOnEqExp : (n : ℝ) / 24 ≤ (a : ℝ) ^ ((n : ℝ) / 12) := by
    rw [Real.rpow_def_of_pos ha0]
    have hl2Impl : (1 : ℝ) / 2 ≤ Real.log a :=
      (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2).trans
        (Real.log_le_log (by norm_num) (by exact_mod_cast ha))
    have := Real.add_one_le_exp (Real.log a * ((n : ℝ) / 12))
    have hn0Impl : (0 : ℝ) ≤ n := by positivity
    nlinarith
  linarith

theorem hboundLeCeil : CorollariesCondition_192 := by
  classical
  intro hbound a ha
  obtain ⟨K, hK⟩ := hbound (1 / 24) (by norm_num)
  set C := (K * (a : ℝ) ^ 2) ^ 2 with hC
  have hC0Impl : 0 ≤ C := by positivity
  refine ⟨1 / 10, by norm_num, ⌈480 * C⌉₊, fun N hN => ?_⟩
  have hN : 480 * C ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  set supportLeLog := {n ∈ Ioc 0 N | 5 / 6 < primeFactorsInProof_3 n}
  set small := {n ∈ Ioc 0 N | ((n : ℕ) : ℝ) ≤ 48 * C}
  set good := {n ∈ Ioc 0 N | primeFactorsInProof_3 n ≤ 5 / 6 ∧ 48 * C < n}
  have hUnivGtGood : (#supportLeLog : ℝ) * (5 / 6) ≤ 2 / 3 * N :=
    calc (#supportLeLog : ℝ) * (5 / 6) = #supportLeLog • (5 / 6 : ℝ) := by rw [nsmul_eq_mul]
      _ ≤ ∑ n ∈ supportLeLog, primeFactorsInProof_3 n :=
          card_nsmul_le_sum _ _ _ fun n hn => (mem_filter.1 hn).2.le
      _ ≤ ∑ n ∈ Ioc 0 N, primeFactorsInProof_3 n :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ =>
            sum_nonneg fun l _ => by positivity
      _ ≤ 2 / 3 * N := iocLeMul_2 N
  have finsuppSingle_53 : (#small : ℝ) ≤ 48 * C := by
    have hsub : small ⊆ Ioc 0 ⌊48 * C⌋₊ := fun n hn => by
      simp only [small, mem_filter, mem_Ioc] at hn ⊢
      exact ⟨hn.1.1, Nat.le_floor hn.2⟩
    calc (#small : ℝ) ≤ #(Ioc 0 ⌊48 * C⌋₊) := by exact_mod_cast card_le_card hsub
      _ = ⌊48 * C⌋₊ := by simp
      _ ≤ 48 * C := Nat.floor_le (by positivity)
  have hcard : (N : ℝ) ≤ #supportLeLog + #small + #good := by
    have hcover : Ioc 0 N ⊆ supportLeLog ∪ small ∪ good := fun n hn => by
      simp only [supportLeLog, small, good, mem_union, mem_filter, hn, true_and]
      by_cases h1 : 5 / 6 < primeFactorsInProof_3 n
      · exact Or.inl (Or.inl h1)
      by_cases h2 : (n : ℝ) ≤ 48 * C
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨not_lt.1 h1, not_le.1 h2⟩
    calc (N : ℝ) = #(Ioc 0 N) := by simp
      _ ≤ #(supportLeLog ∪ small ∪ good) := by exact_mod_cast card_le_card hcover
      _ ≤ #supportLeLog + #small + #good := by
          exact_mod_cast (card_union_le (supportLeLog ∪ small) good).trans
            (add_le_add_left (card_union_le supportLeLog small) _)
  have hgood : (good : Set ℕ) ⊆ {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧
      ¬p ^ 2 ∣ a ^ n - 1 ∧ orderOf (a : ZMod p) = n} := fun n hn => by
    simp only [good, coe_filter, mem_Ioc] at hn
    exact ⟨hn.1.1, hn.1.2, primeEqN hK ha hn.2.1 hn.2.2⟩
  have hfin : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧
      ¬p ^ 2 ∣ a ^ n - 1 ∧ orderOf (a : ZMod p) = n}.Finite :=
    (Set.finite_Iic N).subset fun n hn => hn.2.1
  calc 1 / 10 * (N : ℝ) ≤ #good := by linarith
    _ = (good : Set ℕ).ncard := by rw [Set.ncard_coe_finset]
    _ ≤ _ := by exact_mod_cast Set.ncard_le_ncard hgood hfin

end Corollaries
