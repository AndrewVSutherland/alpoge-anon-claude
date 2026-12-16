module
public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition2

@[expose] public section

namespace Corollaries.ConductorCount

open Finset
open scoped Nat

private theorem rangeBound_93 (K : ℕ) :
    ∑ i ∈ range K, ((i + 2 : ℕ) : ℝ) ^ (-(13 : ℝ) / 12) ≤ 12 := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(13 : ℝ) / 12)) (Set.Icc 1 (1 + K)) :=
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by norm_num)
  have h := hanti.sum_le_integral
  rw [integral_rpow (Or.inr ⟨by norm_num, fun h0 => ?_⟩)] at h
  · have hpos : 0 ≤ ((1 : ℝ) + K) ^ (-(13 : ℝ) / 12 + 1) := by positivity
    calc ∑ i ∈ range K, ((i + 2 : ℕ) : ℝ) ^ (-(13 : ℝ) / 12)
        = ∑ i ∈ range K, (1 + ((i + 1 : ℕ) : ℝ)) ^ (-(13 : ℝ) / 12) := by
          refine sum_congr rfl fun i _ => ?_
          push_cast
          ring_nf
      _ ≤ _ := h
      _ ≤ 12 := by
          rw [Real.one_rpow, div_le_iff_of_neg (by norm_num)]
          linarith
  · rcases Set.mem_uIcc.1 h0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

private theorem sumLePow_23 (S : Finset ℕ) :
    ∑ p ∈ S with 5 ≤ p, (p : ℝ) ^ (-(13 : ℝ) / 12) ≤ 12 := by
  calc ∑ p ∈ S with 5 ≤ p, (p : ℝ) ^ (-(13 : ℝ) / 12)
      ≤ ∑ p ∈ Ico 2 (S.sup id + 2), (p : ℝ) ^ (-(13 : ℝ) / 12) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
        obtain ⟨hpS, hPBound⟩ := mem_filter.1 hp
        have hle : p ≤ S.sup id := le_sup (f := id) hpS
        rw [mem_Ico]
        omega
    _ = ∑ i ∈ range (S.sup id), ((i + 2 : ℕ) : ℝ) ^ (-(13 : ℝ) / 12) := by
        rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
        exact sum_congr rfl fun i _ => by rw [add_comm]
    _ ≤ 12 := rangeBound_93 _

private noncomputable def corollariesConductorCount_17 (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) : ℝ :=
  |rangeFactorizationProd f n| * (n : ℝ) ^ ((1 : ℝ) / 36)

private theorem oneIdentity_212 (hmul : CoprimeCondition_6) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : ZMODCondition_2 f) : corollariesConductorCount_17 f 1 = 1 := by
  simp [corollariesConductorCount_17, (hmul f hf).2.1]

private theorem mulIdentity_1359 (hmul : CoprimeCondition_6) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : ZMODCondition_2 f) {m n : ℕ} (hmn : m.Coprime n) :
    corollariesConductorCount_17 f (m * n) = corollariesConductorCount_17 f m * corollariesConductorCount_17 f n := by
  simp only [corollariesConductorCount_17, (hmul f hf).2.2 m n hmn, abs_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

private theorem factorizationIdentity_8 (hmul : CoprimeCondition_6) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : ZMODCondition_2 f) {n : ℕ} (hn : n ≠ 0) :
    corollariesConductorCount_17 f n = n.factorization.prod fun p e => corollariesConductorCount_17 f (p ^ e) :=
  Nat.multiplicative_factorization _ (fun _ _ h => mulIdentity_1359 hmul hf h)
    (oneIdentity_212 hmul hf) hn

private theorem rangeLeExp_2 (primeFactorsInProof_6 : PrimeHasSumCondition_2) (primeFactorsInProof_8 : HasSumRangeCondition)
    (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (E : ℕ) :
    ∑ e ∈ range E, corollariesConductorCount_17 f (p ^ e) ≤
      (if p = 2 then 2 ^ 17 else 1) * (if p = 3 then 3 ^ 17 else 1) *
        Real.exp (20 * if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0) := by
  simp only [corollariesConductorCount_17, Nat.cast_pow]
  rcases eq_or_ne p 2 with rfl | h2
  · simpa using (primeFactorsInProof_8 f 2 (Or.inl rfl)).2.2 E
  rcases eq_or_ne p 3 with rfl | h3
  · simpa using (primeFactorsInProof_8 f 3 (Or.inr rfl)).2.2 E
  have h5 : 5 ≤ p := by
    by_contra h
    interval_cases p <;> first | omega | norm_num at hp
  simp only [h2, h3, h5, ite_false, ite_true, one_mul]
  refine ((primeFactorsInProof_6 f p hp h5).2 E).trans ?_
  linarith [Real.add_one_le_exp (20 * (p : ℝ) ^ (-(13 : ℝ) / 12))]

theorem factorialNeZeroIcc : CoprimeConditionIccCondition := by
  intro hmul hdivImpl primeFactorsInProof_6 primeFactorsInProof_8 f hf N
  have hN : N ! ≠ 0 := Nat.factorial_ne_zero N
  have hsub : Icc 1 N ⊆ (N !).divisors := fun n hn => by
    obtain ⟨h1, h2⟩ := mem_Icc.1 hn
    exact Nat.mem_divisors.2 ⟨Nat.dvd_factorial h1 h2, hN⟩
  have hexpImpl : Real.exp 240 ≤ 3 ^ 240 := by
    rw [show (240 : ℝ) = (240 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 240
  have hAddEqMulLeMulOfNonnegLeft : ∏ p ∈ (N !).primeFactors, (if p = 2 then (2 : ℝ) ^ 17 else 1) ≤ 2 ^ 17 := by
    rw [prod_ite_eq']
    split_ifs <;> norm_num
  have hPrimeFactorsEqBy : ∏ p ∈ (N !).primeFactors, (if p = 3 then (3 : ℝ) ^ 17 else 1) ≤ 3 ^ 17 := by
    rw [prod_ite_eq']
    split_ifs <;> norm_num
  have hsum : ∑ p ∈ (N !).primeFactors, (if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0) ≤ 12 :=
    (sum_filter _ _).symm.le.trans (sumLePow_23 _)
  calc ∑ n ∈ Icc 1 N, |rangeFactorizationProd f n| * (n : ℝ) ^ ((1 : ℝ) / 36)
      ≤ ∑ n ∈ (N !).divisors, corollariesConductorCount_17 f n :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∏ p ∈ (N !).primeFactors,
          ∑ e ∈ range ((N !).factorization p + 1), corollariesConductorCount_17 f (p ^ e) := by
        rw [← hdivImpl ℝ (fun p e => corollariesConductorCount_17 f (p ^ e))
          (fun _ => by simpa using oneIdentity_212 hmul hf) _ hN]
        exact sum_congr rfl fun n hn =>
          factorizationIdentity_8 hmul hf (Nat.pos_of_mem_divisors hn).ne'
    _ ≤ ∏ p ∈ (N !).primeFactors, ((if p = 2 then 2 ^ 17 else 1) * (if p = 3 then 3 ^ 17 else 1) *
          Real.exp (20 * if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0)) :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by unfold corollariesConductorCount_17; positivity)
          fun _ hp => rangeLeExp_2 primeFactorsInProof_6 primeFactorsInProof_8 f (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ (N !).primeFactors, (if p = 2 then (2 : ℝ) ^ 17 else 1)) *
          (∏ p ∈ (N !).primeFactors, (if p = 3 then (3 : ℝ) ^ 17 else 1)) *
          Real.exp (20 * ∑ p ∈ (N !).primeFactors,
            (if 5 ≤ p then (p : ℝ) ^ (-(13 : ℝ) / 12) else 0)) := by
        rw [prod_mul_distrib, prod_mul_distrib, mul_sum, Real.exp_sum]
    _ ≤ 2 ^ 17 * 3 ^ 17 * Real.exp (20 * 12) := by
        gcongr
    _ ≤ corollariesConductorCount_5 := by
        rw [corollariesConductorCount_5, show (20 : ℝ) * 12 = 240 by norm_num]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [show (6 : ℝ) ^ 17 = 2 ^ 17 * 3 ^ 17 by norm_num]
        gcongr

end Corollaries.ConductorCount
