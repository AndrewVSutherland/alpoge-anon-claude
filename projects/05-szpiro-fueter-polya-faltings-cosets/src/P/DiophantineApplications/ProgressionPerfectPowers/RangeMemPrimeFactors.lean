module
public import P.DiophantineApplications.ProgressionPerfectPowers.RangeDivisibility
public import P.DiophantineApplications.ProgressionPerfectPowers.RangeIdentity
public import P.DiophantineApplications.ProgressionPerfectPowers.RangeSqrt

@[expose] public section

namespace Corollaries

private lemma factorialIdentity_25 {p m : ℕ} (hp : p.Prime) (hm : m < p ^ 2) :
    (Nat.factorial m).factorization p = m / p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  rw [Nat.factorization_factorial hp (b := 2) (Nat.log_lt_of_lt_pow hm0.ne' hm)]
  simp

private lemma factorizationIdentity_6 {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (f : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  rw [Nat.factorization_prod fun q hq => pow_ne_zero _ (hs q hq).ne_zero, Finset.sum_apply']
  split_ifs with hps
  · rw [Finset.sum_eq_single p (fun q hq hqp => by
        simp [Nat.factorization_pow, (hs q hq).factorization, hqp]) (by simp [hps])]
    simp [Nat.factorization_pow, (hs p hps).factorization]
  · refine Finset.sum_eq_zero fun q hq => ?_
    have hqp : q ≠ p := fun h => hps (h ▸ hq)
    simp [Nat.factorization_pow, (hs q hq).factorization, hqp]
private lemma rangeLeFactorial_3 {n d k y p : ℕ} (hn : 0 < n) (hp : p.Prime) (hcop : p.Coprime d)
    (hy : progressionProduct n d k = y ^ 2) (hkH : k ≤ corollariesInProof_22 n d k) (hsq : corollariesInProof_22 n d k < p ^ 2) :
    (progressionProduct n d k).factorization p ≤ (Nat.factorial k).factorization p +
      ((Nat.factorial k).factorization p - 2 * (Nat.factorial (k / 2)).factorization p) := by
  have hPowEqLtOfLeOfLt_2 : k < p ^ 2 := lt_of_le_of_lt hkH hsq
  have hdivImpl : k / 2 / p = k / p / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [factorialIdentity_25 hp hPowEqLtOfLeOfLt_2,
    factorialIdentity_25 hp (lt_of_le_of_lt (Nat.div_le_self _ _) hPowEqLtOfLeOfLt_2), hdivImpl]
  have hlo := rangeBound_10 n k hp.pos hcop
  have hhi := rangeLeAdd_2 n k hp.pos hcop
  have hcard := rangeIdentity_56 k hn hp hsq
  have heven : (progressionProduct n d k).factorization p = 2 * y.factorization p := by
    rw [hy, Nat.factorization_pow]
    simp
  omega

private lemma rangeLeFactorial_2 {n d k p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hPLeSqrt : p ≤ Nat.sqrt (corollariesInProof_22 n d k)) :
    (progressionProduct n d k).factorization p ≤
      (Nat.factorial k).factorization p + (rangeSqrt (corollariesInProof_22 n d k)).factorization p := by
  have hmem : p ∈ (Finset.range (Nat.sqrt (corollariesInProof_22 n d k) + 1)).filter Nat.Prime :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hPLeSqrt), hp⟩
  have hS : (rangeSqrt (corollariesInProof_22 n d k)).factorization p = Nat.log p (corollariesInProof_22 n d k) := by
    unfold rangeSqrt
    rw [factorizationIdentity_6 (fun q hq => (Finset.mem_filter.1 hq).2)]
    simp [hmem]
  rw [hS]
  exact rangeLeFactorial k hn hp hpd
theorem rangeMemPrimeFactors {n d k y : ℕ} (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d)
    (hy : progressionProduct n d k = y ^ 2) (hH : corollariesInProof_22 n d k * corollariesInProof_22 n d k < k ^ 3) :
    progressionProduct n d k * ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p ∣
      Nat.factorial k * (Nat.factorial k / Nat.factorial (k / 2) ^ 2) * rangeSqrt (corollariesInProof_22 n d k) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hH
    · exact hk
  have hkH : k ≤ corollariesInProof_22 n d k := by
    have := Nat.le_mul_of_pos_right (k - 1) hd
    unfold corollariesInProof_22
    omega
  have hLeRflIdentity_45 : IsPerfectPowerProgression n d k y 2 := ⟨hn, hd, hnd, le_rfl, hy⟩
  have hA0Impl : progressionProduct n d k ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le hn (Nat.le_add_right _ _))
  have hD0 : ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hFactorialEqBy_10 : Nat.factorial (k / 2) ^ 2 ∣ Nat.factorial k := by
    rw [sq]
    exact (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial (by omega))
  have hC0Impl : Nat.factorial k / Nat.factorial (k / 2) ^ 2 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hFactorialEqBy_10) (by positivity)).ne'
  have hS0 : rangeSqrt (corollariesInProof_22 n d k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (Finset.mem_filter.1 hp).2.ne_zero
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hA0Impl hD0)
    (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) hC0Impl) hS0)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul hA0Impl hD0, Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) hC0Impl) hS0,
    Nat.factorization_mul (Nat.factorial_ne_zero _) hC0Impl, Nat.factorization_div hFactorialEqBy_10, Nat.factorization_pow]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [factorizationIdentity_6 (fun q hq => Nat.prime_of_mem_primeFactors hq)]
  have hDle : (if p ∈ d.primeFactors then (Nat.factorial k).factorization p else 0) ≤
      (Nat.factorial k).factorization p := by
    split_ifs <;> omega
  by_cases hA : (progressionProduct n d k).factorization p = 0
  · rw [hA]
    omega
  have hpd : ¬ p ∣ d := by
    intro hpd
    refine hA (Nat.factorization_eq_zero_of_not_dvd fun hCoeffMemComap => ?_)
    rw [progressionProduct, (Nat.Prime.prime hp).dvd_finsetProd_iff] at hCoeffMemComap
    obtain ⟨i, -, hi⟩ := hCoeffMemComap
    have hpn : p ∣ n := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpd i)).1 hi
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hnd hpn hpd)
  have hpk : p < k := lt_of_not_ge fun hkp =>
    hA (Nat.factorization_eq_zero_of_not_dvd (rangeDivisibility hLeRflIdentity_45 hp hkp hH))
  have hpD : p ∉ d.primeFactors := fun h => hpd (Nat.dvd_of_mem_primeFactors h)
  simp only [hpD, ite_false]
  have hcop : p.Coprime d := (Nat.Prime.coprime_iff_not_dvd hp).2 hpd
  by_cases hsq : corollariesInProof_22 n d k < p ^ 2
  · have := rangeLeFactorial_3 hn hp hcop hy hkH hsq
    omega
  · have := rangeLeFactorial_2 hn hp hpd (Nat.le_sqrt'.2 (not_lt.1 hsq))
    omega
end Corollaries
