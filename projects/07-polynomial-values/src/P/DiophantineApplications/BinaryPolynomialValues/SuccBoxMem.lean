module
public import P.DiophantineApplications.BinaryPolynomialValues.Range

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues

namespace AbsPowPosAndPosOrNegAndNegOfMulPosTheory

def succBoxMem {ι : Type*} (k : ℕ) (a : ℝ) (aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 : Finset ι) (c : ι → ℝ) (p d : ι → ℕ) (s t : ℝ) : ℝ :=
  a * s ^ 2 * t ^ k + ∑ i ∈ aevalIdentityEqArithmeticAction, c i * t ^ d i + ∑ i ∈ mvPolynomialIdeal_2, c i * s ^ p i * t ^ d i

theorem finsuppBound {σ Y : ℝ} (hσ : 0 < σ) (hY : 1 ≤ Y) (hYBound_2 : σ ≤ Y) {k p j : ℕ} (hp : 1 ≤ p)
    (hpj : p + j ≤ k + 1) (hNeInProof : ¬ (p = 1 ∧ j = k)) :
    Y * ((2 * σ) ^ p * Y ^ j) ≤ 2 ^ p * (σ * (1 + σ)) * Y ^ k := by
  have hValuationEqBy_4 : 0 ≤ Y ^ k := by positivity
  rcases Nat.lt_or_ge p 2 with h | h
  · obtain rfl : p = 1 := by omega
    have hj : j + 1 ≤ k := by omega
    have h1 : Y ^ (j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ 1 * Y ^ j) = 2 * σ * Y ^ (j + 1) := by ring
      _ ≤ 2 * σ * Y ^ k := by gcongr
      _ ≤ 2 ^ 1 * (σ * (1 + σ)) * Y ^ k := by
        have h3 : 0 ≤ σ ^ 2 * Y ^ k := by positivity
        nlinarith [h3]
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have hj : q + j + 1 ≤ k := by omega
    have h1 : σ ^ q ≤ Y ^ q := pow_le_pow_left₀ hσ.le hYBound_2 q
    have h2 : Y ^ (q + j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ (q + 2) * Y ^ j) = 2 ^ (q + 2) * σ ^ 2 * (σ ^ q * Y ^ (j + 1)) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * (Y ^ q * Y ^ (j + 1)) := by gcongr
      _ = 2 ^ (q + 2) * σ ^ 2 * Y ^ (q + j + 1) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * Y ^ k := by gcongr
      _ ≤ 2 ^ (q + 2) * (σ * (1 + σ)) * Y ^ k := by gcongr; nlinarith

theorem sMemEval {ι : Type*} (k : ℕ) (a : ℝ) (ha : a ≠ 0) (aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 : Finset ι) (c : ι → ℝ) (p d : ι → ℕ)
    (hSA : ∀ i ∈ aevalIdentityEqArithmeticAction, c i ≠ 0) (hinj : Set.InjOn d aevalIdentityEqArithmeticAction)
    (hSR : ∀ i ∈ mvPolynomialIdeal_2, 1 ≤ p i ∧ p i + d i ≤ k + 1 ∧ ¬ (p i = 1 ∧ d i = k)) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
      G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧
        e * B ≤ |t i| ∧ e * |t i| ≤ B ∧ |succBoxMem k a aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 c p d (s i) (t i)| ≤ G) →
      |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = e ^ 2 := ⟨_, rfl⟩
  have kInProof : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨existsSingle, subalgebraExpSym, hA⟩ := mulLeRange_5 aevalIdentityEqArithmeticAction c d kInProof hSA hinj
  obtain ⟨ModelClosedConditionCondition, hMulDistinct_2⟩ : ∃ x : ℝ, x = ∑ i ∈ mvPolynomialIdeal_2, |c i| * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨hAbsPow_6, hKP⟩ : ∃ x : ℝ, x = ∑ i ∈ mvPolynomialIdeal_2, |c i| * p i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨hAbsPow_5, hMulEqLeTrans_2⟩ : ∃ x : ℝ, x = ∑ i ∈ mvPolynomialIdeal_2, |c i| * d i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨hQuotient, hKQ⟩ : ∃ x : ℝ, x = 4 * k * |a| + max existsSingle 0 * (1 + 4 * |a| + ModelClosedConditionCondition) + hAbsPow_5 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ x : ℝ, x = |a| * ρ ^ k := ⟨_, rfl⟩
  have ha0 : 0 < |a| := abs_pos.mpr ha
  have hL0Impl : 0 < L := by rw [hL]; positivity
  have hSumNonnegIdentity_20 : 0 ≤ ModelClosedConditionCondition := by rw [hMulDistinct_2]; exact Finset.sum_nonneg fun i _ => by positivity
  have hSumNonnegIdentity_26 : 0 ≤ hAbsPow_6 := by rw [hKP]; exact Finset.sum_nonneg fun i _ => by positivity
  have hSumNonnegIdentity_21 : 0 ≤ hAbsPow_5 := by rw [hMulEqLeTrans_2]; exact Finset.sum_nonneg fun i _ => by positivity
  have hMaxEqLeMaxRight_13 : 0 ≤ max existsSingle 0 := le_max_right _ _
  have hMulEqMulNonneg_29 : 0 ≤ hQuotient := by rw [hKQ]; positivity
  have hq0Impl : 0 ≤ (hAbsPow_6 + 2 + hQuotient) / L := by positivity
  refine ⟨2 + |subalgebraExpSym| + (hAbsPow_6 + 2 + hQuotient) / L, by linarith [abs_nonneg subalgebraExpSym], ?_⟩
  intro B σ G s t hB hPowLeMul_2 hσ hG hs _ht hpts
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = 2 + |subalgebraExpSym| + (hAbsPow_6 + 2 + hQuotient) / L := ⟨_, rfl⟩
  rw [← hC] at hB hPowLeMul_2 ⊢
  have extInProof_5 : hAbsPow_6 + 2 + hQuotient ≤ C * L := by
    have h1 : (hAbsPow_6 + 2 + hQuotient) / L * L = hAbsPow_6 + 2 + hQuotient := div_mul_cancel₀ _ hL0Impl.ne'
    have h2 : 0 ≤ (2 + |subalgebraExpSym|) * L := by positivity
    rw [hC, add_mul, h1]; linarith
  have submoduleMatrix_8 : 2 ≤ C := by rw [hC]; linarith [abs_nonneg subalgebraExpSym]
  have evalEvalInProof_14 : subalgebraExpSym ≤ C := by rw [hC]; linarith [le_abs_self subalgebraExpSym]
  obtain ⟨hAbsPow_2, hAbsPow_9, hAbsPow, hAbsPow_3, hv0Impl⟩ := hpts 0
  obtain ⟨hAbsPow_8, hAbsPow_7, hWithTopEqLtOfLeOfLt, hAbsPow_4, hv1⟩ := hpts 1
  have hB0 : 0 < B := by linarith
  have algebraMapInProof_146 : 0 < σ := by
    by_contra hn
    rw [not_lt] at hn
    linarith [mul_le_mul_of_nonneg_right hn hB0.le]
  have he1 : e ≤ 1 := by
    have h1 : e * (e * B) ≤ B := le_trans (mul_le_mul_of_nonneg_left hAbsPow he.le) hAbsPow_3
    by_contra hn
    rw [not_le] at hn
    have h3 : 1 < e * e := one_lt_mul_of_lt_of_le hn hn.le
    have h4 : B < (e * e) * B := lt_mul_of_one_lt_left hB0 h3
    rw [mul_assoc] at h4
    linarith
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = B / e := ⟨_, rfl⟩
  have matrixInProof_88 : B ≤ Y := by rw [hY, le_div_iff₀ he]; exact mul_le_of_le_one_right hB0.le he1
  have hY0Impl : 0 < Y := by linarith
  have hHahnSeriesIdentity : 1 ≤ Y := by linarith
  have hYBound_2 : σ ≤ Y := by linarith
  have htY : ∀ i, |t i| ≤ Y := fun i => by
    rw [hY, le_div_iff₀ he]; linarith [(hpts i).2.2.2.1]
  have hMaxSqrtEqBy : ∀ i, ρ * Y ≤ |t i| := fun i => by
    have h1 : ρ * Y = e * B := by rw [hρ, hY]; field_simp
    rw [h1]; exact (hpts i).2.2.1
  have hMulEqLeTrans_22 : C ≤ σ * Y := le_trans hPowLeMul_2 (mul_le_mul_of_nonneg_left matrixInProof_88 algebraMapInProof_146.le)
  have hClosedBallMembership_2 : C ≤ Y := le_trans hB matrixInProof_88
  have hAddEqBy_94 : 1 + σ ≤ σ * Y := by
    have h2 : σ * 2 ≤ σ * Y := mul_le_mul_of_nonneg_left (by linarith) algebraMapInProof_146.le
    linarith
  have hAddEqBy_154 : (1 + σ) * C ≤ 2 * (σ * Y) := by
    have h2 : σ * C ≤ σ * Y := mul_le_mul_of_nonneg_left hClosedBallMembership_2 algebraMapInProof_146.le
    have h3 : (1 + σ) * C = C + σ * C := by ring
    linarith
  have hG0Impl : 0 ≤ G := le_trans (abs_nonneg _) hv0Impl
  have evalAlgebraMapInProof_5 : G ≤ σ ^ 2 * Y ^ k :=
    le_trans hG (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0.le matrixInProof_88 k) (by positivity))
  have hw1 : ∀ i ∈ mvPolynomialIdeal_2, Y * ((2 * σ) ^ p i * Y ^ d i) ≤ 2 ^ p i * (σ * (1 + σ)) * Y ^ k :=
    fun i hi => finsuppBound algebraMapInProof_146 hHahnSeriesIdentity hYBound_2 (hSR i hi).1 (hSR i hi).2.1 (hSR i hi).2.2
  have hw2Impl : ∀ i ∈ mvPolynomialIdeal_2, (2 * σ) ^ p i * Y ^ d i ≤ 2 ^ p i * σ ^ 2 * Y ^ k := fun i hi => by
    have h3 : 2 ^ p i * (σ * (1 + σ)) * Y ^ k ≤ Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by
      have h4 : 0 ≤ (2 : ℝ) ^ p i * σ * Y ^ k := by positivity
      calc 2 ^ p i * (σ * (1 + σ)) * Y ^ k = (2 ^ p i * σ * Y ^ k) * (1 + σ) := by ring
        _ ≤ (2 ^ p i * σ * Y ^ k) * (σ * Y) := mul_le_mul_of_nonneg_left hAddEqBy_94 h4
        _ = Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by ring
    exact le_of_mul_le_mul_left (le_trans (hw1 i hi) h3) hY0Impl
  have hspImpl : ∀ i, ∀ n : ℕ, |s i| ^ n ≤ (2 * σ) ^ n := fun i n =>
    pow_le_pow_left₀ (abs_nonneg _) (hpts i).2.1 n
  have htp : ∀ i, ∀ n : ℕ, |t i| ^ n ≤ Y ^ n := fun i n => pow_le_pow_left₀ (abs_nonneg _) (htY i) n
  obtain ⟨subringInProof_36, hPR⟩ : ∃ x : ℝ, x = ∑ i ∈ mvPolynomialIdeal_2, c i * rangeInProof_83 (s 0) (s 1) (p i) * t 0 ^ d i := ⟨_, rfl⟩
  obtain ⟨FixMemMvPolynomialSymplecticGroup, hOneLeMul_3⟩ : ∃ x : ℝ, x = ∑ i ∈ aevalIdentityEqArithmeticAction, c i * rangeInProof_83 (t 0) (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨MatrixTraceCondition, hQR⟩ : ∃ x : ℝ, x = ∑ i ∈ mvPolynomialIdeal_2, c i * s 1 ^ p i * rangeInProof_83 (t 0) (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = a * (s 0 + s 1) * t 0 ^ k + subringInProof_36 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = a * s 1 ^ 2 * rangeInProof_83 (t 0) (t 1) k + FixMemMvPolynomialSymplecticGroup + MatrixTraceCondition := ⟨_, rfl⟩
  have hidImpl : succBoxMem k a aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 c p d (s 0) (t 0) - succBoxMem k a aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 c p d (s 1) (t 1) =
      (s 0 - s 1) * P + (t 0 - t 1) * Q := by
    have eA : ∑ i ∈ aevalIdentityEqArithmeticAction, c i * t 0 ^ d i - ∑ i ∈ aevalIdentityEqArithmeticAction, c i * t 1 ^ d i = (t 0 - t 1) * FixMemMvPolynomialSymplecticGroup := by
      rw [← Finset.sum_sub_distrib, hOneLeMul_3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i) * powEqRange_7 (t 0) (t 1) (d i)
    have eRImpl : ∑ i ∈ mvPolynomialIdeal_2, c i * s 0 ^ p i * t 0 ^ d i - ∑ i ∈ mvPolynomialIdeal_2, c i * s 1 ^ p i * t 1 ^ d i =
        (s 0 - s 1) * subringInProof_36 + (t 0 - t 1) * MatrixTraceCondition := by
      rw [← Finset.sum_sub_distrib, hPR, hQR, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i * t 0 ^ d i) * powEqRange_7 (s 0) (s 1) (p i) +
        (c i * s 1 ^ p i) * powEqRange_7 (t 0) (t 1) (d i)
    have mulBoundInProof_3 := powEqRange_7 (t 0) (t 1) k
    simp only [succBoxMem]
    rw [hP, hQ]
    linear_combination eA + eRImpl + (a * s 1 ^ 2) * mulBoundInProof_3
  have hSubringEqBy_24 : 2 * σ * Y * |subringInProof_36| ≤ hAbsPow_6 * (σ * (1 + σ)) * Y ^ k := by
    have h1 : 2 * σ * Y * |subringInProof_36| ≤
        ∑ i ∈ mvPolynomialIdeal_2, 2 * σ * Y * (|c i| * |rangeInProof_83 (s 0) (s 1) (p i)| * |t 0| ^ d i) := by
      rw [← Finset.mul_sum, hPR]
      refine mul_le_mul_of_nonneg_left
        (le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)) (by positivity)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_mul, abs_pow]
    refine le_trans h1 ?_
    rw [hKP, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hq := rangeLePow_12 (hpts 0).2.1 (hpts 1).2.1 (p i)
    calc 2 * σ * Y * (|c i| * |rangeInProof_83 (s 0) (s 1) (p i)| * |t 0| ^ d i)
        = |c i| * ((2 * σ) * |rangeInProof_83 (s 0) (s 1) (p i)|) * (Y * |t 0| ^ d i) := by ring
      _ ≤ |c i| * (p i * (2 * σ) ^ p i) * (Y * Y ^ d i) := by
          gcongr
          exact htY 0
      _ = |c i| * p i * (Y * ((2 * σ) ^ p i * Y ^ d i)) := by ring
      _ ≤ |c i| * p i * (2 ^ p i * (σ * (1 + σ)) * Y ^ k) :=
          mul_le_mul_of_nonneg_left (hw1 i hi) (by positivity)
      _ = |c i| * p i * 2 ^ p i * (σ * (1 + σ)) * Y ^ k := by ring
  have hSubringEqBy_2 : |subringInProof_36| ≤ L * σ * Y ^ k := by
    have hpos : 0 < 2 * σ * Y := by positivity
    have hValuationEqBy_4 : 0 ≤ Y ^ k := by positivity
    have h1 : 2 * σ * Y * (C * |subringInProof_36|) ≤ 2 * σ * Y * (hAbsPow_6 * σ * Y ^ k) := by
      calc 2 * σ * Y * (C * |subringInProof_36|) = C * (2 * σ * Y * |subringInProof_36|) := by ring
        _ ≤ C * (hAbsPow_6 * (σ * (1 + σ)) * Y ^ k) := by gcongr
        _ = (hAbsPow_6 * σ * Y ^ k) * ((1 + σ) * C) := by ring
        _ ≤ (hAbsPow_6 * σ * Y ^ k) * (2 * (σ * Y)) := by gcongr
        _ = 2 * σ * Y * (hAbsPow_6 * σ * Y ^ k) := by ring
    have h2 : C * |subringInProof_36| ≤ hAbsPow_6 * σ * Y ^ k := le_of_mul_le_mul_left h1 hpos
    have h3 : hAbsPow_6 * σ * Y ^ k ≤ (C * L) * σ * Y ^ k := by gcongr; linarith
    have h4 : C * |subringInProof_36| ≤ C * (L * σ * Y ^ k) := by linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  have hsub : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hsum : |s 0 + s 1| = |s 0| + |s 1| := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos (by linarith)]
    · rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg (by linarith)]; ring
  have hmainImpl : 2 * (L * σ * Y ^ k) ≤ |a * (s 0 + s 1) * t 0 ^ k| := by
    rw [abs_mul, abs_mul, abs_pow, hsum, hL]
    have h1 : (ρ * Y) ^ k ≤ |t 0| ^ k := pow_le_pow_left₀ (by positivity) (hMaxSqrtEqBy 0) k
    have h2 : 2 * σ ≤ |s 0| + |s 1| := by linarith
    calc 2 * (|a| * ρ ^ k * σ * Y ^ k) = |a| * (2 * σ) * (ρ * Y) ^ k := by ring
      _ ≤ |a| * (|s 0| + |s 1|) * |t 0| ^ k := by gcongr
  have hPb : L * σ * Y ^ k ≤ |P| := by
    have h1 := abs_add_le P (-subringInProof_36)
    rw [abs_neg, show P + -subringInProof_36 = a * (s 0 + s 1) * t 0 ^ k by rw [hP]; ring] at h1
    linarith
  have hA1 : |∑ i ∈ aevalIdentityEqArithmeticAction, c i * t 1 ^ d i| ≤ (1 + 4 * |a| + ModelClosedConditionCondition) * (σ ^ 2 * Y ^ k) := by
    have hR1 : |∑ i ∈ mvPolynomialIdeal_2, c i * s 1 ^ p i * t 1 ^ d i| ≤ ModelClosedConditionCondition * (σ ^ 2 * Y ^ k) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [hMulDistinct_2, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |c i| * |s 1| ^ p i * |t 1| ^ d i ≤ |c i| * ((2 * σ) ^ p i * Y ^ d i) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hspImpl 1 (p i)) (htp 1 (d i)) (by positivity)
              (by positivity)) (abs_nonneg _)
        _ ≤ |c i| * (2 ^ p i * σ ^ 2 * Y ^ k) := mul_le_mul_of_nonneg_left (hw2Impl i hi) (abs_nonneg _)
        _ = |c i| * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have hM1 : |a * s 1 ^ 2 * t 1 ^ k| ≤ 4 * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |a| * |s 1| ^ 2 * |t 1| ^ k ≤ |a| * (2 * σ) ^ 2 * Y ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hspImpl 1 2) (abs_nonneg _)) (htp 1 k)
              (by positivity) (by positivity)
        _ = 4 * |a| * (σ ^ 2 * Y ^ k) := by ring
    have e1 : ∑ i ∈ aevalIdentityEqArithmeticAction, c i * t 1 ^ d i =
        succBoxMem k a aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k -
        ∑ i ∈ mvPolynomialIdeal_2, c i * s 1 ^ p i * t 1 ^ d i := by
      simp only [succBoxMem]; ring
    rw [e1]
    have h4 := hsub (succBoxMem k a aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k)
      (∑ i ∈ mvPolynomialIdeal_2, c i * s 1 ^ p i * t 1 ^ d i)
    have h5 := hsub (succBoxMem k a aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 c p d (s 1) (t 1)) (a * s 1 ^ 2 * t 1 ^ k)
    linarith
  have hQb : Y * |Q| ≤ hQuotient * (σ ^ 2 * Y ^ k) := by
    have hq1Impl : Y * |a * s 1 ^ 2 * rangeInProof_83 (t 0) (t 1) k| ≤ 4 * k * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow]
      have hq := rangeLePow_12 (htY 0) (htY 1) k
      calc Y * (|a| * |s 1| ^ 2 * |rangeInProof_83 (t 0) (t 1) k|)
          = |a| * |s 1| ^ 2 * (Y * |rangeInProof_83 (t 0) (t 1) k|) := by ring
        _ ≤ |a| * (2 * σ) ^ 2 * (k * Y ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hspImpl 1 2) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = 4 * k * |a| * (σ ^ 2 * Y ^ k) := by ring
    have hq2Impl : Y * |FixMemMvPolynomialSymplecticGroup| ≤ max existsSingle 0 * ((1 + 4 * |a| + ModelClosedConditionCondition) * (σ ^ 2 * Y ^ k)) := by
      have h1 := hA Y (t 0) (t 1) (by linarith) (htY 0) (htY 1) (hMaxSqrtEqBy 1)
      rw [← hOneLeMul_3] at h1
      calc Y * |FixMemMvPolynomialSymplecticGroup| ≤ existsSingle * |∑ i ∈ aevalIdentityEqArithmeticAction, c i * t 1 ^ d i| := h1
        _ ≤ max existsSingle 0 * |∑ i ∈ aevalIdentityEqArithmeticAction, c i * t 1 ^ d i| :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ max existsSingle 0 * ((1 + 4 * |a| + ModelClosedConditionCondition) * (σ ^ 2 * Y ^ k)) := mul_le_mul_of_nonneg_left hA1 hMaxEqLeMaxRight_13
    have hq3 : Y * |MatrixTraceCondition| ≤ hAbsPow_5 * (σ ^ 2 * Y ^ k) := by
      rw [hQR, hMulEqLeTrans_2, Finset.sum_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hY0Impl.le) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow]
      have hq := rangeLePow_12 (htY 0) (htY 1) (d i)
      calc Y * (|c i| * |s 1| ^ p i * |rangeInProof_83 (t 0) (t 1) (d i)|)
          = |c i| * |s 1| ^ p i * (Y * |rangeInProof_83 (t 0) (t 1) (d i)|) := by ring
        _ ≤ |c i| * (2 * σ) ^ p i * (d i * Y ^ d i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hspImpl 1 (p i)) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = |c i| * d i * ((2 * σ) ^ p i * Y ^ d i) := by ring
        _ ≤ |c i| * d i * (2 ^ p i * σ ^ 2 * Y ^ k) :=
            mul_le_mul_of_nonneg_left (hw2Impl i hi) (by positivity)
        _ = |c i| * d i * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have h4 : |Q| ≤ |a * s 1 ^ 2 * rangeInProof_83 (t 0) (t 1) k| + |FixMemMvPolynomialSymplecticGroup| + |MatrixTraceCondition| := by
      rw [hQ]
      linarith [abs_add_le (a * s 1 ^ 2 * rangeInProof_83 (t 0) (t 1) k) FixMemMvPolynomialSymplecticGroup,
        abs_add_le (a * s 1 ^ 2 * rangeInProof_83 (t 0) (t 1) k + FixMemMvPolynomialSymplecticGroup) MatrixTraceCondition]
    have h5 := mul_le_mul_of_nonneg_left h4 hY0Impl.le
    rw [hKQ]
    linarith
  have hFinrankEqSubmodule : |s 0 - s 1| * |P| ≤ 2 * G + |t 0 - t 1| * |Q| := by
    have h1 : (s 0 - s 1) * P =
        (succBoxMem k a aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 c p d (s 0) (t 0) - succBoxMem k a aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 c p d (s 1) (t 1)) -
        (t 0 - t 1) * Q := by rw [hidImpl]; ring
    rw [← abs_mul, h1]
    have h2 := hsub (succBoxMem k a aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 c p d (s 0) (t 0) - succBoxMem k a aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 c p d (s 1) (t 1))
      ((t 0 - t 1) * Q)
    have h3 := hsub (succBoxMem k a aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 c p d (s 0) (t 0)) (succBoxMem k a aevalIdentityEqArithmeticAction mvPolynomialIdeal_2 c p d (s 1) (t 1))
    rw [abs_mul] at h2
    linarith
  have hfin2 : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) ≤
      2 * G * Y + hQuotient * |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by
    have h1 : |s 0 - s 1| * (L * σ * Y ^ k) ≤ |s 0 - s 1| * |P| :=
      mul_le_mul_of_nonneg_left hPb (abs_nonneg _)
    have h2 : |t 0 - t 1| * (Y * |Q|) ≤ |t 0 - t 1| * (hQuotient * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_left hQb (abs_nonneg _)
    have h3 : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) = Y * (|s 0 - s 1| * (L * σ * Y ^ k)) := by ring
    have h4 := mul_le_mul_of_nonneg_left (le_trans h1 hFinrankEqSubmodule) hY0Impl.le
    rw [h3]
    linarith
  have hW : |s 0 - s 1| ≤ C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) := by
    have hpos : 0 < L * σ * Y ^ (k + 1) := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    have e1 : C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) * (L * σ * Y ^ (k + 1)) =
        (C * L) * (G * Y + |t 0 - t 1| * (σ ^ 2 * Y ^ k)) := by
      have hOrderOfIdentity := algebraMapInProof_146.ne'
      have hSqrtBound_2 := hY0Impl.ne'
      field_simp
      ring
    rw [e1]
    have h1 : 0 ≤ G * Y := by positivity
    have h2 : 0 ≤ |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by positivity
    have h3 : 2 * (G * Y) ≤ (C * L) * (G * Y) := mul_le_mul_of_nonneg_right (by linarith) h1
    have h4 : hQuotient * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) ≤ (C * L) * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    linarith
  refine le_trans hW (mul_le_mul_of_nonneg_left ?_ (by linarith))
  gcongr

end AbsPowPosAndPosOrNegAndNegOfMulPosTheory

end Arithmetic.Deduction.BinaryValues
