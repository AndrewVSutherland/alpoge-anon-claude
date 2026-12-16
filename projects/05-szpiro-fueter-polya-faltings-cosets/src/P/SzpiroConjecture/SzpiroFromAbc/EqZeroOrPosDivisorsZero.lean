module
public import P.SzpiroConjecture.SzpiroFromAbc.CorollariesCondition

@[expose] public section

namespace Corollaries

private lemma addLeMax_14 {r : ℝ} (hr : 1 < r) (e : ℕ) :
    (e + 1 : ℝ) ≤ max 1 (1 / (r - 1)) * r ^ e := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hB : 1 + (e : ℝ) * (r - 1) ≤ r ^ e := by
    have h := one_add_mul_le_pow (a := r - 1) (by linarith) e
    rwa [add_sub_cancel] at h
  have hK1 : (1 : ℝ) ≤ max 1 (1 / (r - 1)) := le_max_left _ _
  have hK2 : 1 / (r - 1) ≤ max 1 (1 / (r - 1)) := le_max_right _ _
  have hKr : 1 ≤ max 1 (1 / (r - 1)) * (r - 1) := (div_le_iff₀ hr1).mp hK2
  calc (e + 1 : ℝ) ≤ max 1 (1 / (r - 1)) * (1 + e * (r - 1)) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg e : (0 : ℝ) ≤ e) (sub_nonneg.mpr hKr)]
    _ ≤ max 1 (1 / (r - 1)) * r ^ e := mul_le_mul_of_nonneg_left hB (by linarith)

private lemma addLePow_86 {k : ℕ} (hk : 1 ≤ k) :
    1 + 1 / (2 * (k : ℝ)) ≤ (2 : ℝ) ^ (1 / (k : ℝ)) := by
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have differentiableOnEqExp : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h1 : 1 / (2 * (k : ℝ)) ≤ Real.log 2 * (1 / (k : ℝ)) := by
    rw [show 1 / (2 * (k : ℝ)) = (1 / 2) * (1 / (k : ℝ)) by field_simp]
    exact mul_le_mul_of_nonneg_right differentiableOnEqExp.le (by positivity)
  calc 1 + 1 / (2 * (k : ℝ)) ≤ Real.log 2 * (1 / (k : ℝ)) + 1 := by linarith
    _ ≤ Real.exp (Real.log 2 * (1 / (k : ℝ))) := Real.add_one_le_exp _

private lemma maxLeMul {k : ℕ} (hk : 1 ≤ k) :
    max 1 (1 / ((2 : ℝ) ^ (1 / (k : ℝ)) - 1)) ≤ 2 * (k : ℝ) := by
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := addLePow_86 hk
  have hpos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  refine max_le (by linarith) ?_
  rw [div_le_iff₀ (by linarith)]
  have : 1 ≤ 2 * (k : ℝ) * (1 / (2 * (k : ℝ))) := by field_simp; rfl
  nlinarith

private lemma addLeMax_15 {k : ℕ} (hk : 1 ≤ k) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (e + 1 : ℝ) ≤ (if p < 2 ^ k then 2 * (k : ℝ) else 1) * ((p : ℝ) ^ e) ^ (1 / (k : ℝ)) := by
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h2p : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpowImpl : ((p : ℝ) ^ e) ^ (1 / (k : ℝ)) = ((p : ℝ) ^ (1 / (k : ℝ))) ^ e := by
    rw [← Real.rpow_natCast_mul hp0, ← Real.rpow_mul_natCast hp0, mul_comm]
  rw [hpowImpl]
  split_ifs with h
  · calc (e + 1 : ℝ) ≤ max 1 (1 / ((2 : ℝ) ^ (1 / (k : ℝ)) - 1)) *
          ((2 : ℝ) ^ (1 / (k : ℝ))) ^ e :=
          addLeMax_14 (Real.one_lt_rpow (by norm_num) hδ) e
      _ ≤ 2 * (k : ℝ) * ((2 : ℝ) ^ (1 / (k : ℝ))) ^ e :=
          mul_le_mul_of_nonneg_right (maxLeMul hk) (by positivity)
      _ ≤ 2 * (k : ℝ) * ((p : ℝ) ^ (1 / (k : ℝ))) ^ e := by
          gcongr
  · replace h := not_lt.mp h
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / (k : ℝ)) := by
      have hle : ((2 : ℝ) ^ k) ≤ p := by exact_mod_cast h
      calc (2 : ℝ) = ((2 : ℝ) ^ k) ^ (1 / (k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hk0Impl.ne',
              Real.rpow_one]
        _ ≤ (p : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_le_rpow (by positivity) hle hδ.le
    have he : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
    calc (e + 1 : ℝ) ≤ 2 ^ e := by exact_mod_cast he
      _ ≤ ((p : ℝ) ^ (1 / (k : ℝ))) ^ e := pow_le_pow_left₀ (by norm_num) h2 e
      _ = 1 * ((p : ℝ) ^ (1 / (k : ℝ))) ^ e := (one_mul _).symm

theorem eqZeroOrPosDivisorsZero_2 : DivisorsCardCondition_6 := by
  intro k n hk
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hK : (1 : ℝ) ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity
  have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast
    rfl
  rw [Nat.card_divisors hn.ne', hn', ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  push_cast
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors,
          ((if p < 2 ^ k then 2 * (k : ℝ) else 1) *
            ((p : ℝ) ^ n.factorization p) ^ (1 / (k : ℝ))) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity)
          (fun p hp => addLeMax_15 hk (Nat.prime_of_mem_primeFactors hp) _)
    _ = (∏ p ∈ n.primeFactors, (if p < 2 ^ k then 2 * (k : ℝ) else 1)) *
          ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ (1 / (k : ℝ)) :=
        Finset.prod_mul_distrib
    _ ≤ (2 * (k : ℝ)) ^ 2 ^ k *
          ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ (1 / (k : ℝ)) := by
        gcongr
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        refine pow_le_pow_right₀ hK ?_
        calc (n.primeFactors.filter (· < 2 ^ k)).card
            ≤ (Finset.range (2 ^ k)).card :=
              Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          _ = 2 ^ k := Finset.card_range _

end Corollaries
