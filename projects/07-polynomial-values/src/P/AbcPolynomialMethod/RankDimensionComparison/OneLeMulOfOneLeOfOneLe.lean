import P.AbcPolynomialMethod.RankDimensionComparison.ComputableComparisonConstant

noncomputable section
namespace Arithmetic.E.ConstantFamily
namespace LeMinDivDivTheory

def oneLeMulOfOneLeOfOneLe_2 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def oneLeMulOfOneLeOfOneLe_5 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * oneLeMulOfOneLeOfOneLe_2 b k + 2 * b)
def oneLeMulOfOneLeOfOneLe_3 (b n k : ℕ) : ℕ := (3 ^ (25 + b) * oneLeMulOfOneLeOfOneLe_2 b k ^ (b + 2)) ^ (8 * n ^ 2)
def oneLeMulOfOneLeOfOneLe (b n k : ℕ) : ℕ := 7 * n * oneLeMulOfOneLeOfOneLe_3 b n k * b * oneLeMulOfOneLeOfOneLe_2 b k ^ 3 * oneLeMulOfOneLeOfOneLe_5 b n k ^ 2

theorem comparisonConstantEqMatrix (b n k : ℕ) :
    comparisonConstant b n k = 100 * b * n * oneLeMulOfOneLeOfOneLe_2 b k ^ 3 * oneLeMulOfOneLeOfOneLe_5 b n k * oneLeMulOfOneLeOfOneLe b n k ^ (2 * b) + 100 := rfl

theorem powIdentity_897 (b k : ℕ) : (oneLeMulOfOneLeOfOneLe_2 b k : ℝ) =
    100 * ((b:ℝ) + 1) * ((k:ℝ) * ((10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) * k + 1)) := by
  unfold oneLeMulOfOneLeOfOneLe_2; push_cast; ring

theorem addIdentity_660 (b n k : ℕ) : (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) = 4 * n * (5 + ((b:ℝ) + 2) * (oneLeMulOfOneLeOfOneLe_2 b k : ℝ) + 2 * b) := by
  unfold oneLeMulOfOneLeOfOneLe_5; push_cast; ring

theorem powIdentity_845 (b n k : ℕ) : (oneLeMulOfOneLeOfOneLe_3 b n k : ℝ) = ((3:ℝ) ^ (25 + b) * (oneLeMulOfOneLeOfOneLe_2 b k : ℝ) ^ (b + 2)) ^ (8 * n ^ 2) := by
  unfold oneLeMulOfOneLeOfOneLe_3; push_cast; ring

theorem powIdentity_1099 (b n k : ℕ) : (oneLeMulOfOneLeOfOneLe b n k : ℝ) =
    7 * n * (oneLeMulOfOneLeOfOneLe_3 b n k : ℝ) * b * (oneLeMulOfOneLeOfOneLe_2 b k : ℝ) ^ 3 * (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) ^ 2 := by
  unfold oneLeMulOfOneLeOfOneLe; push_cast; ring

theorem comparisonConstantEqPow (b n k : ℕ) : (comparisonConstant b n k : ℝ) =
    100 * b * n * (oneLeMulOfOneLeOfOneLe_2 b k : ℝ) ^ 3 * (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) * (oneLeMulOfOneLeOfOneLe b n k : ℝ) ^ (2 * b) + 100 := by
  rw [comparisonConstantEqMatrix]; push_cast; ring

theorem powIdentity_546 (E e Y P Q : ℝ) (b : ℕ) :
    E ^ 2 * Y ^ (2 * b) * (e ^ 2 * (P ^ b * Q ^ b * Q ^ b)) = (E * e) ^ 2 * (Y ^ 2 * P * Q ^ 2) ^ b := by
  ring

theorem powIdentity_1165 (Y P Q R : ℝ) (b : ℕ) : (Y * (P * Q * R)) ^ b = Y ^ b * (P ^ b * Q ^ b * R ^ b) := by
  simp only [mul_pow]

theorem oneLeMinMax (hC : MaxMinMaxCondition) {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) : 1 ≤ (oneLeMulOfOneLeOfOneLe_2 b k : ℝ) * minMax_2 b k := by
  have finiteIndexInProof_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hValueEqZero_15 : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hc0, hc1⟩ := hC.1 b hb
  have hE := powIdentity_897 b k
  have hE0 : 0 < (oneLeMulOfOneLeOfOneLe_2 b k : ℝ) := by rw [hE]; positivity
  generalize hExpSymNonneg : (10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) = C at hc1 hE
  have hC0Impl : 0 ≤ C := hc0.trans hc1
  have hk0Impl : (0:ℝ) ≤ k := by linarith
  have hK1 : 1 ≤ (k:ℝ) * (C * k + 1) := by nlinarith [mul_nonneg (mul_nonneg hC0Impl hk0Impl) hk0Impl]
  have h1 : 100 * ((b:ℝ) + 1) ≤ oneLeMulOfOneLeOfOneLe_2 b k := by rw [hE]; exact le_mul_of_one_le_right (by positivity) hK1
  have h2 : (k:ℝ) * (maxInProof_15 b * k + 1) ≤ oneLeMulOfOneLeOfOneLe_2 b k := by
    rw [hE]
    calc (k:ℝ) * (maxInProof_15 b * k + 1) ≤ k * (C * k + 1) := by gcongr
      _ ≤ 100 * ((b:ℝ) + 1) * (k * (C * k + 1)) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hpos : 0 < (k:ℝ) * (maxInProof_15 b * k + 1) :=
    mul_pos (by linarith) (by nlinarith [mul_nonneg hc0 hk0Impl])
  have heq : minMax_2 b k = min 1 (min (1 / (100 * ((b:ℝ) + 1))) ((1 / (k:ℝ)) / (maxInProof_15 b * k + 1))) := rfl
  have hminImpl : 1 / (oneLeMulOfOneLeOfOneLe_2 b k : ℝ) ≤ minMax_2 b k := by
    rw [heq]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [div_le_iff₀ hE0]; linarith
    · exact one_div_le_one_div_of_le (by positivity) h1
    · rw [div_div]; exact one_div_le_one_div_of_le hpos h2
  rw [div_le_iff₀ hE0] at hminImpl; linarith

theorem maxSqrtBound {b n : ℕ} {e E : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (he1 : e ≤ 1)
    (hOneLeMul_5 : 1 ≤ E * e) :
    20 ≤ maxSqrt b n e ∧ maxSqrt b n e ≤ 4 * n * (5 + ((b:ℝ) + 2) * E + 2 * b) ∧
      Real.exp (maxSqrt b n e ^ 2 / 2) ≤ ((3:ℝ) ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) := by
  have finiteIndexInProof_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hDivLeIffIdentity_4 : 1 / e ≤ E := by rw [div_le_iff₀ he0]; linarith
  have hie : 1 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
  have differentiableOnEqExp : Real.log (1 / e) ≤ E := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 / e); linarith
  have hLogNonneg : 0 ≤ Real.log (1 / e) := Real.log_nonneg hie
  have hLogIdentity_5 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3); linarith
  have hLogEqLogNonneg_84 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA : maxSqrt b n e = 4 * n * max 5 (Real.sqrt (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) := rfl
  have hExpEqIdeal : Real.exp (25 + (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) ≤
      (3:ℝ) ^ (25 + b) * E ^ (b + 2) := by
    have h1 : Real.exp 25 ≤ (3:ℝ) ^ 25 := by
      have : Real.exp 25 = Real.exp 1 ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 25
    have h2 : Real.exp (((b:ℝ) + 2) * Real.log (1 / e)) = (1 / e) ^ (b + 2) := by
      rw [show ((b:ℝ) + 2) = ((b + 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    have h3 : Real.exp ((b:ℝ) * Real.log 3) = (3:ℝ) ^ b := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [Real.exp_add, Real.exp_add, h2, h3, pow_add (3:ℝ) 25 b]
    calc Real.exp 25 * ((1 / e) ^ (b + 2) * 3 ^ b) ≤ 3 ^ 25 * (E ^ (b + 2) * 3 ^ b) := by gcongr
      _ = 3 ^ 25 * 3 ^ b * E ^ (b + 2) := by ring
  generalize hAddLeL : ((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3 = L at hA hExpEqIdeal
  have hL0Impl : 0 ≤ L := by
    rw [← hAddLeL]; exact add_nonneg (mul_nonneg (by positivity) hLogNonneg) (mul_nonneg (by positivity) hLogEqLogNonneg_84)
  have logDiscr_23 : L ≤ ((b:ℝ) + 2) * E + 2 * b := by
    have h1 := mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity : (0:ℝ) ≤ (b:ℝ) + 2)
    have h2 := mul_le_mul_of_nonneg_left hLogIdentity_5 (by positivity : (0:ℝ) ≤ (b:ℝ))
    rw [← hAddLeL]; linarith
  have hsq : Real.sqrt L ≤ 1 + L := by
    calc Real.sqrt L ≤ Real.sqrt ((1 + L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + L := Real.sqrt_sq (by linarith)
  have hDvdIdentity : (5:ℝ) ≤ max 5 (Real.sqrt L) := le_max_left _ _
  have hm : max 5 (Real.sqrt L) ≤ 5 + L := max_le (by linarith) (by linarith)
  have hm2Impl : (max 5 (Real.sqrt L)) ^ 2 ≤ 25 + L := by
    rcases le_total 5 (Real.sqrt L) with h | h
    · rw [max_eq_right h, Real.sq_sqrt hL0Impl]; linarith
    · rw [max_eq_left h]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hA2 : maxSqrt b n e ^ 2 / 2 ≤ ((8 * n ^ 2 : ℕ) : ℝ) * (25 + L) := by
      rw [hA]; push_cast
      have : (4 * (n:ℝ) * max 5 (Real.sqrt L)) ^ 2 / 2 = 8 * (n:ℝ) ^ 2 * (max 5 (Real.sqrt L)) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hm2Impl (by positivity)
    calc Real.exp (maxSqrt b n e ^ 2 / 2) ≤ Real.exp (((8 * n ^ 2 : ℕ) : ℝ) * (25 + L)) := Real.exp_le_exp.mpr hA2
      _ = Real.exp (25 + L) ^ (8 * n ^ 2) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hExpEqIdeal _

theorem oneLePow_12 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hOneLeMul_5 : 1 ≤ E * e)
    (hMaxSqrtBound : 20 ≤ maxSqrt b n e) (hMaxSqrtLeAb : maxSqrt b n e ≤ Ab) (hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2)) :
    1 ≤ (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ b * maxMaxSqrt b n e := by
  have finiteIndexInProof_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [maxMaxSqrt, expMaxSqrt, maxSqrtExp]
  generalize hFactorialBound : maxSqrt b n e = A at hMaxSqrtBound hMaxSqrtLeAb hHZ ⊢
  generalize hCenterEqTop : Real.exp (-A ^ 2 / 2) = Z at hHZ ⊢
  have hA0Impl : 0 < A := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hb0Impl : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn0Impl : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : 7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2 := by
    field_simp
    try ring
  calc (1:ℝ) ≤ (7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2) ^ b := by
        apply one_le_pow₀
        refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le ?_ hHZ) (one_le_pow₀ hOneLeMul_5)) (one_le_pow₀ ?_)
        · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
        · rw [le_div_iff₀ hA0Impl]; linarith
    _ = (7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))) ^ b := by
        rw [key]
    _ = _ := powIdentity_1165 _ _ _ _ b

theorem powBoundInProof_1019 {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hOneLeMul_5 : 1 ≤ E * e)
    (hE : 1 ≤ E) (hH : 1 ≤ H)
    (hMaxSqrtBound : 20 ≤ maxSqrt b n e) (hMaxSqrtLeAb : maxSqrt b n e ≤ Ab) (hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2)) :
    (b * n : ℝ) / (e ^ 2 * (expMaxSqrt b n e * (e * maxSqrtExp b n e) ^ b)) ≤
      b * n * E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) := by
  have finiteIndexInProof_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [expMaxSqrt, maxSqrtExp]
  generalize hFactorialBound : maxSqrt b n e = A at hMaxSqrtBound hMaxSqrtLeAb hHZ ⊢
  generalize hCenterEqTop : Real.exp (-A ^ 2 / 2) = Z at hHZ ⊢
  have hZ0 : 0 < Z := by rw [← hCenterEqTop]; exact Real.exp_pos _
  have hA0Impl : 0 < A := by linarith
  have hOneLeMulOfOneLeOfOneLe_6 : 1 ≤ Ab := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hb0Impl : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hn0Impl : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hD : 0 < e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b) := by
    have : (0:ℝ) < n := by linarith
    positivity
  have key : E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b))
      = (E * e) ^ 2 * ((7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2) ^ b :=
    powIdentity_546 _ _ _ _ _ b
  have key2Impl : (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 4 * (Ab / A) ^ 2 * (7 * n * H * b ^ 2 * E ^ 2 * Ab ^ 2) := by
    field_simp
    try ring
  have h1 : 1 ≤ E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b)) := by
    rw [key, key2Impl]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeMul_5) (one_le_pow₀ ?_)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ hHZ) (one_le_pow₀ hOneLeMul_5)) (one_le_pow₀ ?_)) ?_
    · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    · rw [le_div_iff₀ hA0Impl]; linarith
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH)
        (one_le_pow₀ finiteIndexInProof_16)) (one_le_pow₀ hE)) (one_le_pow₀ hOneLeMulOfOneLeOfOneLe_6)
  rw [div_le_iff₀ hD]
  have hbnImpl : (0:ℝ) ≤ b * n := by positivity
  have := mul_le_mul_of_nonneg_left h1 hbnImpl
  linarith

end LeMinDivDivTheory

set_option maxHeartbeats 1000000 in
open LeMinDivDivTheory in
theorem oneLeMulOfOneLeOfOneLe_4 : ArithmeticConstantFamilyCondition_12 := by
  intro hC b n k hb hn hk
  have finiteIndexInProof_16 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he0, he1, -, -⟩ := hC.2 b k hk
  have hOneLeMul_5 := oneLeMinMax hC hb hk
  generalize naturalInProof_39 : (oneLeMulOfOneLeOfOneLe_2 b k : ℝ) = E at hOneLeMul_5
  have hE0 : (0:ℝ) ≤ E := by rw [← naturalInProof_39]; positivity
  have hE : 1 ≤ E := by nlinarith [mul_nonneg hE0 (sub_nonneg.2 he1)]
  obtain ⟨hMaxSqrtBound, hMaxSqrtLeAb, hMvPolynomialNeMulNeZero_2⟩ := maxSqrtBound hb hn he0 he1 hOneLeMul_5
  have hCompInProof_11 := addIdentity_660 b n k
  have hHc := powIdentity_845 b n k
  have hLocGt := powIdentity_1099 b n k
  have hF := comparisonConstantEqPow b n k
  rw [naturalInProof_39] at hCompInProof_11 hHc hLocGt hF
  rw [← hCompInProof_11] at hMaxSqrtLeAb
  rw [← hHc] at hMvPolynomialNeMulNeZero_2
  generalize (oneLeMulOfOneLeOfOneLe_5 b n k : ℝ) = Ab at hMaxSqrtLeAb hCompInProof_11 hLocGt hF
  generalize (oneLeMulOfOneLeOfOneLe_3 b n k : ℝ) = H at hMvPolynomialNeMulNeZero_2 hHc hLocGt
  generalize (oneLeMulOfOneLeOfOneLe b n k : ℝ) = Y at hLocGt hF
  generalize (comparisonConstant b n k : ℝ) = F at hF ⊢
  generalize he : minMax_2 b k = e at *
  have hA0Impl : 0 < maxSqrt b n e := by linarith
  have hOneLeMulOfOneLeOfOneLe_6 : 1 ≤ Ab := by linarith
  have hX1 : 1 ≤ Real.exp (maxSqrt b n e ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hH : 1 ≤ H := hX1.trans hMvPolynomialNeMulNeZero_2
  have hHZ : 1 ≤ H * Real.exp (-(maxSqrt b n e) ^ 2 / 2) := by
    have h0 : Real.exp (maxSqrt b n e ^ 2 / 2) * Real.exp (-(maxSqrt b n e) ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show maxSqrt b n e ^ 2 / 2 + -(maxSqrt b n e) ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rw [← h0]; exact mul_le_mul_of_nonneg_right hMvPolynomialNeMulNeZero_2 (Real.exp_pos _).le
  have hvImpl := oneLePow_12 hb hn he0 hOneLeMul_5 hMaxSqrtBound hMaxSqrtLeAb hHZ
  have hx := powBoundInProof_1019 hb hn he0 hOneLeMul_5 hE hH hMaxSqrtBound hMaxSqrtLeAb hHZ
  rw [← hLocGt] at hvImpl hx
  have hY : 1 ≤ Y := by
    rw [hLocGt]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH) finiteIndexInProof_16)
      (one_le_pow₀ hE)) (one_le_pow₀ hOneLeMulOfOneLeOfOneLe_6)
  have hYbEqLam : 1 ≤ Y ^ b := one_le_pow₀ hY
  have hSubringBound_6 : 1 ≤ Y ^ (2 * b) := one_le_pow₀ hY
  have hbnImpl : 1 ≤ (b:ℝ) * n := one_le_mul_of_one_le_of_one_le finiteIndexInProof_16 hnR
  have hE2Impl : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have hMap_3 : 1 ≤ E ^ 3 := one_le_pow₀ hE
  set M := (b:ℝ) * n * E ^ 3 * Ab * Y ^ (2 * b) with hM
  have hF' : F = 100 * M + 100 := by rw [hF, hM]; ring
  have hM0Impl : Ab ≤ M := by
    have : M = Ab * ((b * n) * E ^ 3 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbnImpl hMap_3) hSubringBound_6)
  have hM1 : Ab * E ≤ M := by
    have : M = Ab * E * ((b * n) * E ^ 2 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hbnImpl hE2Impl) hSubringBound_6)
  have hM2 : Y ^ b ≤ M := by
    have : M = Y ^ b * ((b * n) * E ^ 3 * Ab * Y ^ b) := by rw [hM, two_mul, pow_add]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hbnImpl hMap_3) hOneLeMulOfOneLeOfOneLe_6) hYbEqLam)
  have hM3 : Ab * E ^ 3 ≤ M := by
    have : M = Ab * E ^ 3 * ((b * n) * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hbnImpl hSubringBound_6)
  have varsX_2 : (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) ≤ M := by
    have : M = (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) * (E * Ab) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hE hOneLeMulOfOneLeOfOneLe_6)
  have hMaxSqrtEqLeDivIff : 1 ≤ Ab / maxSqrt b n e := by rw [le_div_iff₀ hA0Impl]; linarith
  have onePoint_30 : e / maxSqrt b n e ≤ 1 := by rw [div_le_iff₀ hA0Impl]; linarith
  have realInProof_32 : 0 ≤ e / maxSqrt b n e := by positivity
  have hMaxSqrtEqMulLeOfLeOneLeft : e * (e / maxSqrt b n e) ≤ 1 := (mul_le_of_le_one_left realInProof_32 he1).trans onePoint_30
  have hMaxSqrtIdentity_2 : 0 ≤ e * (e / maxSqrt b n e) := by positivity
  refine ⟨by linarith, ?_, by linarith, ?_, ?_⟩
  · calc (1:ℝ) ≤ (Ab / maxSqrt b n e) * (E * e) := one_le_mul_of_one_le_of_one_le hMaxSqrtEqLeDivIff hOneLeMul_5
      _ = Ab * E * (e / maxSqrt b n e) := by ring
      _ ≤ F * (e / maxSqrt b n e) := mul_le_mul_of_nonneg_right (by linarith) realInProof_32
  · have hv0Impl : 0 ≤ maxMaxSqrt b n e := by nlinarith
    calc (1:ℝ) ≤ Y ^ b * maxMaxSqrt b n e :=   hvImpl
      _ = (2 * Y ^ b) * (maxMaxSqrt b n e /    2) := by ring
      _ ≤ F * (maxMaxSqrt b n e / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · apply max_le
    · have hs : maxMaxSqrt_2 b n e = max 3 (8 / (e * (e * (e / maxSqrt b n e)))) := rfl
      rw [hs]
      apply max_le (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have h8Impl := one_le_mul_of_one_le_of_one_le hMaxSqrtEqLeDivIff (one_le_pow₀ (n := 3) hOneLeMul_5)
      calc (8:ℝ) ≤ 8 * ((Ab / maxSqrt b n e) * (E * e) ^ 3) := by linarith
        _ = 8 * Ab * E ^ 3 * (e * (e * (e / maxSqrt b n e))) := by ring
        _ ≤ F * (e * (e * (e / maxSqrt b n e))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hs : maxMaxSqrt_3 b n e = max 2 (|maxSqrt_2 b n e + e * (e / maxSqrt b n e)| + 2) := rfl
      have hr : maxSqrt_2 b n e = max (5 * maxSqrtExp b n e)
          (Real.sqrt ((b * n : ℝ) / (e ^ 2 * (expMaxSqrt b n e * (e * maxSqrtExp b n e) ^ b)))) := rfl
      have hMaxIdentity_18 : (0:ℝ) ≤ b * n * E ^ 2 * Y ^ (2 * b) := by positivity
      have hsq : Real.sqrt ((b * n : ℝ) / (e ^ 2 * (expMaxSqrt b n e * (e * maxSqrtExp b n e) ^ b))) ≤
          1 + b * n * E ^ 2 * Y ^ (2 * b) := by
        calc _ ≤ Real.sqrt ((1 + b * n * E ^ 2 * Y ^ (2 * b)) ^ 2) := Real.sqrt_le_sqrt (hx.trans (by nlinarith [hMaxIdentity_18]))
          _ = _ := Real.sqrt_sq (by linarith)
      have hnuImpl : maxSqrtExp b n e ≤ 1 := by unfold maxSqrtExp; exact onePoint_30
      have kInProof : 0 ≤ maxSqrt_2 b n e := by rw [hr]; exact le_max_of_le_right (Real.sqrt_nonneg _)
      have hρ : maxSqrt_2 b n e ≤ 6 + b * n * E ^ 2 * Y ^ (2 * b) := by
        rw [hr]; exact max_le (by linarith) (by linarith)
      rw [hs]
      apply max_le (by linarith)
      rw [abs_of_nonneg (add_nonneg kInProof hMaxSqrtIdentity_2)]
      linarith

end Arithmetic.E.ConstantFamily
