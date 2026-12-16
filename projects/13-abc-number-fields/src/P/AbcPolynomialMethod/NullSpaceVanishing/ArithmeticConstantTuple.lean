import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.PowBoundLeTrans

open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple

theorem intermediateFieldEqPow (k s : ℕ) (hk : 1 ≤ k) :
    intermediateFieldInProof_2 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have hk0Impl : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCImpl; field_simp
  unfold intermediateFieldInProof_2 mvPolynomialBound mvPolynomialGt
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold eCImpl
  push_cast
  field_simp
  ring

theorem powBoundInProof_163 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem powIdentity_58 (k s : ℕ) (hk : 1 ≤ k) :
    intermediateFieldInProof_7 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold intermediateFieldInProof_7
  rw [intermediateFieldEqPow k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem oneStrictBound_12 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : intermediateFieldIoc_2 k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0Impl : (0 : ℝ) < k := by linarith
  have hq : 0 < mvPolynomialGt k := by unfold mvPolynomialGt; positivity
  have hreImpl : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCImpl; field_simp
  have hr0 : 0 ≤ eCImpl k / (k : ℝ) ^ 2 := by rw [hreImpl]; positivity
  have hPowLeT_2 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [hreImpl, div_le_one (by positivity)]; linarith
  have hMulNonneg : (k : ℝ) * (eCImpl k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [hreImpl, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htermImpl : ∀ i ∈ Finset.Ioc 0 s,
      mvPolynomialBound k s i ≤ 1 / (4 * mvPolynomialGt k) * (eCImpl k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold mvPolynomialBound
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [if_neg h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, mvPolynomialBound k s i ≤ 1 / (4 * mvPolynomialGt k) * (k * (eCImpl k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum htermImpl).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
        Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have intermediateFieldAdjoin_53 : intermediateFieldInProof_2 k s ≤ 1 / 2 := by
    rw [intermediateFieldEqPow k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast powBoundInProof_163 k s hk
  have hqs : mvPolynomialGt k * ∑ i ∈ Finset.Ioc 0 s, mvPolynomialBound k s i ≤ (k * (eCImpl k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ mvPolynomialGt k * (1 / (4 * mvPolynomialGt k) * (k * (eCImpl k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold intermediateFieldIoc_2
  linarith

theorem intermediateFieldPos_2 (k s : ℕ) (hk : 1 ≤ k) : 0 < intermediateFieldInProof_2 k s := by
  have hX2 := powBoundInProof_163 k s hk
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [intermediateFieldEqPow k s hk]
  exact one_div_pos.mpr hXPos

end Arithmetic.ConstantTuple
