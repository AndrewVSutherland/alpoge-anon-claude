import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.PowBoundLeTrans

open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple

theorem addLeFactorial_6 (k : ℕ) : k < 2 ^ k := Nat.lt_two_pow_self

theorem mulLePow_77 : ∀ k : ℕ, k * k ≤ 2 * 2 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | k + 4 => by
    have ih := mulLePow_77 (k + 3)
    rw [pow_succ]
    nlinarith

theorem powStrictBound_92 (k a b : ℕ) (hk : 1 ≤ k) (ha : a ≤ 1024 * (2 ^ k) ^ 3)
    (hb : b ≤ 1024 * (2 ^ k) ^ 6) : a * 3 ^ (k * k) + b < 2 ^ 2 ^ (k + 4) := by
  have hw2Impl : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hkkImpl := mulLePow_77 k
  have hP : 3 ^ (k * k) ≤ 2 ^ (4 * 2 ^ k) := by
    calc 3 ^ (k * k) ≤ 4 ^ (k * k) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (k * k)) := by rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPowIdentity_11 : (2 ^ k) ^ 3 ≤ 2 ^ (4 * 2 ^ k) := by
    calc (2 ^ k) ^ 3 ≤ (2 ^ 2 ^ k) ^ 3 := Nat.pow_le_pow_left (addLeFactorial_6 _).le _
      _ = 2 ^ (2 ^ k * 3) := by rw [pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hY : 256 ≤ 2 ^ (4 * 2 ^ k) := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : 2 ^ 2 ^ (k + 4) = (2 ^ (4 * 2 ^ k)) ^ 4 := by
    rw [← pow_mul]; congr 1; rw [pow_add]; ring
  rw [hL]
  set Y := 2 ^ (4 * 2 ^ k) with hAlgebraMapEqAeval
  set w := 2 ^ k with hw
  have h1 : a * 3 ^ (k * k) ≤ 1024 * Y ^ 2 := by
    calc a * 3 ^ (k * k) ≤ (1024 * w ^ 3) * Y := Nat.mul_le_mul ha hP
      _ ≤ (1024 * Y) * Y := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hPowIdentity_11) le_rfl
      _ = 1024 * Y ^ 2 := by ring
  have h2 : b ≤ 1024 * Y ^ 2 := by
    calc b ≤ 1024 * w ^ 6 := hb
      _ = 1024 * (w ^ 3) ^ 2 := by ring
      _ ≤ 1024 * Y ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hPowIdentity_11 2)
  have h3 : 2048 * Y ^ 2 < Y ^ 4 := by
    have h4 : 65536 ≤ Y ^ 2 := by nlinarith
    have : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
    rw [this]; nlinarith
  linarith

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

theorem powBoundInProof_1666 (k s : ℕ) (hs : s ≤ k) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
  have hw := (addLeFactorial_6 k).le
  have h4 : k ^ 4 ≤ 2 ^ (4 * k) := by
    calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
      _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
  have h2 : k ^ 2 + k ≤ 2 ^ (2 * k + 1) := by
    have ha : k ^ 2 ≤ 2 ^ (2 * k) := by
      calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hb : k ≤ 2 ^ (2 * k) := hw.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc k ^ 2 + k ≤ 2 * 2 ^ (2 * k) := by omega
      _ = 2 ^ (2 * k + 1) := by rw [pow_succ]; ring
  have h12 : 12 * k ^ 4 ≤ 2 ^ (4 * k + 4) := by
    calc 12 * k ^ 4 ≤ 16 * 2 ^ (4 * k) := by omega
      _ = 2 ^ (4 * k + 4) := by rw [pow_add]; ring
  have hValuationIdentity_11 : (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ ((4 * k + 4) * k) := by
    rw [pow_mul]
    calc (12 * k ^ 4) ^ (s - 1) ≤ (2 ^ (4 * k + 4)) ^ (s - 1) := Nat.pow_le_pow_left h12 _
      _ ≤ (2 ^ (4 * k + 4)) ^ k := Nat.pow_le_pow_right (by positivity) (by omega)
  calc 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)
      ≤ 2 ^ 10 * 2 ^ (4 * k) * 2 ^ (2 * k + 1) * 2 ^ ((4 * k + 4) * k) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h4) h2) hValuationIdentity_11
    _ = 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring

theorem powBoundInProof_163 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤ 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem powIdentity_58 (k s : ℕ) (hk : 1 ≤ k) :
    intermediateFieldInProof_7 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold intermediateFieldInProof_7
  rw [intermediateFieldEqPow k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem powBoundInProof_1110 (d n k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    gBImpl d n k s ≤ 2 ^ ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k)) := by
  have h1 : gBImpl d n k s ≤ arithmeticConstantTuple_4 (k * k) (intermediateFieldInProof_7 k s) :=
    powBoundLeTrans.1 (n * d) (k * k) (intermediateFieldInProof_7 k s) (intermediateFieldInProof_7 k s) (Nat.mul_le_mul hn hd) le_rfl
  have h2 := powBoundLeTrans.2 (k * k) (intermediateFieldInProof_7 k s)
  have hX := powBoundInProof_1666 k s hs
  have hw := (addLeFactorial_6 k).le
  have h3 : 8 * intermediateFieldInProof_7 k s + 8 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) := by
    rw [powIdentity_58 k s hk]
    have hA : k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; exact Nat.mul_le_mul hw hX
    have hAddEqAddMem : 1 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := Nat.one_le_two_pow
    have hE : 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) = 16 * 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; ring
    omega
  calc gBImpl d n k s ≤ (8 * intermediateFieldInProof_7 k s + 8) ^ 3 ^ (k * k) := h1.trans h2
    _ ≤ (2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4)) ^ 3 ^ (k * k) := Nat.pow_le_pow_left h3 _
    _ = _ := by rw [← pow_mul]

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
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, Finset.sum_ite_eq']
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

theorem powBoundInProof_1584 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    arithmeticConstantTuple k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
  have hk0Impl : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * eCImpl k) = 4 * (k : ℝ) ^ 4 := by unfold eCImpl; field_simp; ring
  have hc : mvPolynomialBound k s 1 * eCImpl k = 20 * (k : ℝ) ^ 2 * intermediateFieldInProof_2 k s := by unfold intermediateFieldInProof_2; field_simp
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have := powBoundInProof_163 k s hk
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  unfold arithmeticConstantTuple
  rw [he, hc, intermediateFieldEqPow k s hk]
  have h1 : (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) /
      (20 * (k : ℝ) ^ 2 * (1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ))) =
      (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) /
        (20 * (k : ℝ) ^ 2) := by
    field_simp
  rw [h1]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      2 ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
    rw [pow_add (2 : ℕ) ((4 * k + 3) * (k + 1))]
    refine Nat.mul_le_mul ?_ (powBoundInProof_1666 k s hs)
    have hw := (addLeFactorial_6 k).le
    have h4 : 4 * k ^ 4 + 2 ≤ 2 ^ (4 * k + 3) := by
      have : k ^ 4 ≤ 2 ^ (4 * k) := by
        calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
          _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
      have : 1 ≤ 2 ^ (4 * k) := Nat.one_le_two_pow
      calc 4 * k ^ 4 + 2 ≤ 8 * 2 ^ (4 * k) := by omega
        _ = 2 ^ (4 * k + 3) := by rw [pow_add]; ring
    rw [pow_mul]
    calc (4 * k ^ 4 + 2) ^ (s + 1) ≤ (2 ^ (4 * k + 3)) ^ (s + 1) := Nat.pow_le_pow_left h4 _
      _ ≤ (2 ^ (4 * k + 3)) ^ (k + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
  exact_mod_cast hN

theorem powStrictBound_112 (k : ℕ) (hk : 1 ≤ k) : 4 * k ^ 2 + 10 * k + 11 + 1 < 2 ^ 2 ^ (k + 4) := by
  have vAdd_7 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (addLeFactorial_6 k) 6
  have z2Impl := Nat.zero_le (k ^ 2)
  have powMemAddSubmonoid := Nat.zero_le (k ^ 3)
  have finCasesExacts := Nat.zero_le (k ^ 4)
  have connInProof := Nat.zero_le (k ^ 5)
  have connInProof_2 := Nat.zero_le (k ^ 6)
  have := powStrictBound_92 k 0 (4 * k ^ 2 + 10 * k + 11 + 1) hk (by simp) (by nlinarith)
  simpa using this

theorem powStrictBound_65 (k : ℕ) (hk : 1 ≤ k) : (4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k) < 2 ^ 2 ^ (k + 4) := by
  have vAdd_7 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (addLeFactorial_6 k) 6
  have z2Impl := Nat.zero_le (k ^ 2)
  have powMemAddSubmonoid := Nat.zero_le (k ^ 3)
  have finCasesExacts := Nat.zero_le (k ^ 4)
  have connInProof := Nat.zero_le (k ^ 5)
  have connInProof_2 := Nat.zero_le (k ^ 6)
  have := powStrictBound_92 k 0 ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k)) hk (by simp) (by nlinarith)
  simpa using this

theorem powStrictBound_135 (k : ℕ) (hk : 1 ≤ k) :
    (k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5) * 3 ^ (k * k) < 2 ^ 2 ^ (k + 4) := by
  have hPowIdentity_11 : (k + 1) ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (addLeFactorial_6 k) 3
  have z2Impl := Nat.zero_le (k ^ 2)
  have powMemAddSubmonoid := Nat.zero_le (k ^ 3)
  have := powStrictBound_92 k ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5)) 0 hk (by nlinarith) (by simp)
  simpa using this

theorem powStrictBound_142 (k : ℕ) (hk : 1 ≤ k) : 5 * k + 4 + 2 ^ (k + 4) < 2 ^ 2 ^ (k + 4) := by
  have hw := addLeFactorial_6 k
  have expInProof_148 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
  have h1 : 2 ^ k ≤ (2 ^ k) ^ 6 := Nat.le_self_pow (by norm_num) _
  have := powStrictBound_92 k 0 (5 * k + 4 + 2 ^ (k + 4)) hk (by simp) (by rw [expInProof_148]; omega)
  simpa using this

theorem constantSizeCEqPow (k : ℕ) : (constantSizeC k : ℝ) = (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by simp [constantSizeC]

theorem constantSizeCLtIntermediateField (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    arithmeticConstantTuple k s s / constantSizeC k < (intermediateFieldInProof_2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) := by
  have hXD := powBoundInProof_1666 k s hs
  have intermediateFieldAdjoin_53 := intermediateFieldEqPow k s hk
  have E2 := powStrictBound_65 k hk
  have hθ : (1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) ≤ intermediateFieldInProof_2 k s / 2 := by
    rw [intermediateFieldAdjoin_53, pow_succ, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
      exact_mod_cast hXD
    linarith
  rw [div_lt_iff₀ (by rw [constantSizeCEqPow]; positivity)]
  calc arithmeticConstantTuple k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := powBoundInProof_1584 k s hk hs
    _ < ((1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1)) ^ ((4 * k ^ 2 + 2 * k + 1) * k) *
          (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by
        rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity),
          ← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) E2
    _ ≤ (intermediateFieldInProof_2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) * (constantSizeC k : ℝ) := by
        rw [constantSizeCEqPow]; gcongr

theorem intermediateFieldBound_8 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : 2 ≤ intermediateFieldInProof_2 k s * constantSizeC k := by
  have hXD := powBoundInProof_1666 k s hs
  have hX2 := powBoundInProof_163 k s hk
  have E1Impl := powStrictBound_112 k hk
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [intermediateFieldEqPow k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ hXPos]
  have hN : 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ constantSizeC k := by
    calc 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
        ≤ 2 * 2 ^ (4 * k ^ 2 + 10 * k + 11) := Nat.mul_le_mul le_rfl hXD
      _ = 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) E1Impl.le
  exact_mod_cast hN

theorem addLePow_180 (k : ℕ) (hk : 1 ≤ k) :
    3 * k + 4 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (k + 1) * (2 * k + 2) ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    k + 1 ≤ 12 * k ^ 3 ∧ 3 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (4 * k ^ 2 + 2 * k + 1) * k ≤ 12 * k ^ 3 := by
  have h1 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by omega, by omega, by nlinarith⟩

theorem powBoundInProof_1053 (k : ℕ) : 12 * k ^ 3 ≤ 2 ^ (3 * k + 4) := by
  have a : k ^ 3 ≤ 2 ^ (3 * k) := by
    calc k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (addLeFactorial_6 k).le 3
      _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
  calc 12 * k ^ 3 ≤ 16 * 2 ^ (3 * k) := by omega
    _ = 2 ^ (3 * k + 4) := by rw [pow_add]; ring

theorem gLtConstantSizeC (k g e : ℕ) (hk : 1 ≤ k) (hg : g ≤ 2 ^ e) (hExpIdentity_2 : 3 * k + 4 ≤ e)
    (he2Impl : (k + 1) * (2 * k + 2) ≤ e) (he : e * (2 * k + 5) < 2 ^ 2 ^ (k + 4)) :
    g < constantSizeC k ∧ ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ constantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ constantSizeC k := by
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ e := ⟨_, rfl⟩
  rw [← hH] at hg
  have hHL : H ^ (2 * k + 5) ≤ constantSizeC k := by
    rw [hH, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) he.le
  have hELeL : e < 2 ^ 2 ^ (k + 4) := by
    have : e ≤ e * (2 * k + 5) := Nat.le_mul_of_pos_right e (by omega)
    omega
  have ncardInProof_8 : 8 ≤ H := by
    rw [hH]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12 : 12 * k ^ 3 ≤ H := by
    rw [hH]; exact (powBoundInProof_1053 k).trans (Nat.pow_le_pow_right (by norm_num) hExpIdentity_2)
  have hk1Impl : k + 1 ≤ H := by
    have : k + 1 ≤ 12 * k ^ 3 := (addLePow_180 k hk).2.2.1
    omega
  have hk2Impl : (k + 2) ^ (2 * k + 2) ≤ H := by
    have a : k + 2 ≤ 2 ^ (k + 1) := addLeFactorial_6 (k + 1)
    rw [hH]
    calc (k + 2) ^ (2 * k + 2) ≤ (2 ^ (k + 1)) ^ (2 * k + 2) := Nat.pow_le_pow_left a _
      _ = 2 ^ ((k + 1) * (2 * k + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he2Impl
  have hPowEqPowLePowRight_18 : H ^ 5 ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · calc g ≤ H := hg
      _ = 2 ^ e := hH
      _ < 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_lt_pow_right (by norm_num) hELeL
  · have a : (k + 1) * ((g + 2) * (k + 1)) + 2 ≤ H * ((H + H) * H) + H :=
      Nat.add_le_add (Nat.mul_le_mul hk1Impl (Nat.mul_le_mul (Nat.add_le_add hg (by omega)) hk1Impl)) (by omega)
    have b1Impl : 8 * H ^ 3 ≤ H * H ^ 3 := Nat.mul_le_mul_right _ ncardInProof_8
    have b2Impl : H ≤ H ^ 3 := Nat.le_self_pow (by norm_num) H
    have b : H * ((H + H) * H) + H ≤ H ^ 4 := by
      have e1 : H ^ 4 = H * H ^ 3 := by ring
      have e2 : H * ((H + H) * H) = 2 * H ^ 3 := by ring
      omega
    calc ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ H ^ 4 * H :=
          Nat.mul_le_mul (a.trans b) h12
      _ = H ^ 5 := by ring
      _ ≤ H ^ (2 * k + 5) := hPowEqPowLePowRight_18
      _ ≤ constantSizeC k := hHL
  · have b0Impl : g + 2 ≤ H * H := by
      have : 2 * H ≤ H * H := Nat.mul_le_mul_right _ (by omega)
      omega
    have b1Impl : (g + 2) ^ k ≤ H ^ (2 * k) := by
      calc (g + 2) ^ k ≤ (H * H) ^ k := Nat.pow_le_pow_left b0Impl k
        _ = H ^ (2 * k) := by ring
    have b2Impl : H ≤ H ^ (2 * k) := Nat.le_self_pow (by omega) H
    have b3Impl : (g + 2) ^ k + 8 ≤ H ^ (2 * k + 1) := by
      have e1 : H ^ (2 * k + 1) = H ^ (2 * k) * H := pow_succ _ _
      have e2 : H ^ (2 * k) * 2 ≤ H ^ (2 * k) * H := Nat.mul_le_mul le_rfl (by omega)
      omega
    calc (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ H * H ^ (2 * k + 1) := Nat.mul_le_mul hk2Impl b3Impl
      _ = H ^ (2 * k + 2) := by ring
      _ ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ constantSizeC k := hHL

theorem nLeConstantSizeC (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : ∀ d n : ℕ, d ≤ k → n ≤ k →
    gBImpl d n k s < constantSizeC k ∧
    (k + 1 : ℝ) * Real.log ((gBImpl d n k s + 2) * (k + 1)) + 2 ≤ eCImpl k / k * constantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((gBImpl d n k s + 2) ^ k + 8) ≤ constantSizeC k := by
  intro d n hd hn
  have hP1 : 1 ≤ 3 ^ (k * k) := Nat.one_le_pow _ _ (by norm_num)
  have hp := addLePow_180 k hk
  have hcP : k + (4 * k ^ 2 + 10 * k + 11) + 4 ≤ (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) :=
    Nat.le_mul_of_pos_right _ hP1
  have hE : (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) * (2 * k + 5) < 2 ^ 2 ^ (k + 4) := by
    have := powStrictBound_135 k hk
    rw [mul_right_comm]; exact this
  obtain ⟨h1, h2, h3⟩ := gLtConstantSizeC k (gBImpl d n k s) _ hk (powBoundInProof_1110 d n k s hk hs hd hn)
    (hp.1.trans hcP) (hp.2.1.trans hcP) hE
  refine ⟨h1, ?_, h3⟩
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (0 : ℝ) < ((gBImpl d n k s : ℝ) + 2) * (k + 1) := by positivity
  have differentiableOnEqExp := Real.log_le_sub_one_of_pos hx
  have heq : eCImpl k / k * (constantSizeC k : ℝ) = (constantSizeC k : ℝ) / (12 * (k : ℝ) ^ 3) := by
    unfold eCImpl; field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  have hN' : (((k : ℝ) + 1) * (((gBImpl d n k s : ℝ) + 2) * (k + 1)) + 2) * (12 * (k : ℝ) ^ 3) ≤ constantSizeC k := by
    exact_mod_cast h2
  refine le_trans ?_ hN'
  gcongr
  linarith

theorem powLeConstantSizeC (k : ℕ) (hk : 1 ≤ k) : (4 * k ^ 2 + 2 * k + 1) * k ≤ constantSizeC k := by
  have E1Impl := powStrictBound_112 k hk
  have hp := (addLePow_180 k hk).2.2.2.2
  have h3 := powBoundInProof_1053 k
  have hpowImpl : 2 ^ (3 * k + 4) ≤ 2 ^ 2 ^ 2 ^ (k + 4) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have : 3 * k + 4 ≤ 4 * k ^ 2 + 10 * k + 11 + 1 := by omega
    omega
  unfold constantSizeC
  omega

theorem logLeConstantSizeC (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (constantSizeC k) + k * Real.log (k + 1) + 2 ≤ constantSizeC k / (12 * (k : ℝ) ^ 3) := by
  have hw := addLeFactorial_6 k
  have SubPairwiseCondition := powStrictBound_142 k hk
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLogIdentity_3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hL0Impl : (0 : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by positivity
  have hLogEqBy_287 : Real.log (constantSizeC k : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by
    rw [constantSizeCEqPow, Real.log_pow]
    exact mul_le_of_le_one_right hL0Impl hLogIdentity_3.le
  have hlk : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  rw [le_div_iff₀ (by positivity)]
  have hN : (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3) ≤ constantSizeC k := by
    have hPowIdentity_21 := powBoundInProof_1053 k
    have hL2 : 2 ≤ 2 ^ 2 ^ (k + 4) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have a1 : k * 2 ^ 2 ^ (k + 4) + k * k + 2 ≤ (k + 1) ^ 2 * 2 ^ 2 ^ (k + 4) := by nlinarith
    have a2 : (k + 1) ^ 2 ≤ 2 ^ (2 * k) := by
      calc (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    calc (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3)
        ≤ (2 ^ (2 * k) * 2 ^ 2 ^ (k + 4)) * 2 ^ (3 * k + 4) :=
          Nat.mul_le_mul (a1.trans (Nat.mul_le_mul a2 le_rfl)) hPowIdentity_21
      _ = 2 ^ (5 * k + 4 + 2 ^ (k + 4)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ constantSizeC k := Nat.pow_le_pow_right (by norm_num) SubPairwiseCondition.le
  have hN' : ((k : ℝ) * ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) + k * k + 2) * (12 * (k : ℝ) ^ 3) ≤ constantSizeC k := by
    exact_mod_cast hN
  refine le_trans ?_ hN'
  gcongr

theorem intermediateFieldPos_2 (k s : ℕ) (hk : 1 ≤ k) : 0 < intermediateFieldInProof_2 k s := by
  have hX2 := powBoundInProof_163 k s hk
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [intermediateFieldEqPow k s hk]
  exact one_div_pos.mpr hXPos

theorem arithmeticConstantTuple_3 : ConstantSizeCIntermediateField := by
  intro k s hk hs
  exact ⟨constantSizeCLtIntermediateField k s hk hs, intermediateFieldPos_2 k s hk, intermediateFieldBound_8 k s hk hs, oneStrictBound_12 k s hk hs, nLeConstantSizeC k s hk hs, powLeConstantSizeC k hk, logLeConstantSizeC k hk⟩

end Arithmetic.ConstantTuple
