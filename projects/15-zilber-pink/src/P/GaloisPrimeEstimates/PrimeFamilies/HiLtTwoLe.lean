module
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.HiLtInvRpowTheory

def eeInProof (c : ℕ) : ℕ := 10 ^ 6 * (c + 1) ^ 2

theorem oneBound_80 (c : ℕ) : 1 ≤ eeInProof c := by
  unfold eeInProof; nlinarith [Nat.zero_le c]

theorem mBound_21 (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1) ^ 2) : m ≤ eeInProof c :=
  hm.trans (Nat.mul_le_mul_right _ hA)

theorem mBound_26 (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1)) : m ≤ eeInProof c :=
  mBound_21 c hA (hm.trans (Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.le_mul_self _)))

theorem powBoundInProof_904 {T : ℝ} (hT : 2 ≤ T) : 100 * T ^ 2 ≤ T ^ 9 := by
  have h7 : (100 : ℝ) ≤ T ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 7)
  calc 100 * T ^ 2 ≤ T ^ 7 * T ^ 2 := by gcongr
    _ = T ^ 9 := by ring

theorem addLePow_5 {T : ℝ} (hT : 2 ≤ T) (K : ℕ) : (100 * T ^ 2) ^ K ≤ T ^ (9 * K) := by
  rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (powBoundInProof_904 hT) K

theorem powBoundInProof_928 {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) {m k l : ℕ} (hyx : y ≤ x ^ m) (h : m * k ≤ l) :
    y ^ k ≤ x ^ l :=
  (pow_le_pow_left₀ hy hyx k).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hx h)

theorem powBoundInProof_202 {x : ℝ} (hx : 2 ≤ x) {m k : ℕ} (h : m + 1 ≤ k) : 2 * x ^ m ≤ x ^ k := by
  calc 2 * x ^ m ≤ x * x ^ m := by gcongr
    _ = x ^ (m + 1) := by ring
    _ ≤ x ^ k := pow_le_pow_right₀ (by linarith) h

structure DataImpl (c : ℕ) (T lam lo hi S : ℝ) : Prop where
  two_le : 2 ≤ T
  pow_le : T ^ eeInProof c ≤ lam
  hLamLtLo : 0.96 * lam < lo
  hLoLtHi : lo < hi
  hi_lt : hi < 1.09 * lam
  lamLeExp : lam ≤ Real.exp T
  scale : S = (100 * T ^ 2) ^ (c + 1)

namespace DataImpl

variable {c : ℕ} {T lam lo hi S : ℝ} (h : DataImpl c T lam lo hi S)
include h

theorem oneBound_69 : 1 ≤ T := by linarith [h.two_le]

theorem tLeLam : T ≤ lam := by
  have := pow_le_pow_right₀ h.oneBound_69 (oneBound_80 c)
  rw [pow_one] at this
  exact this.trans h.pow_le

theorem lamBound_52 : 2 ≤ lam := h.two_le.trans h.tLeLam

theorem valuePos_9 : 0 < lo := by linarith [h.hLamLtLo, h.lamBound_52]

theorem oneBound_42 : 1 ≤ lo := by linarith [h.hLamLtLo, h.lamBound_52]

theorem oneLeHi : 1 ≤ hi := by linarith [h.oneBound_42, h.hLoLtHi]

theorem hiLeLam : hi ≤ 2 * lam := by linarith [h.hi_lt, h.lamBound_52]

theorem hiLeLam_2 : hi ≤ lam ^ 2 := by nlinarith [h.hiLeLam, h.lamBound_52]

theorem hiLtMul : hi < 2 * lo := by linarith [h.hi_lt, h.hLamLtLo, h.lamBound_52]

theorem setoidBound : S ≤ T ^ (9 * (c + 1)) := h.scale ▸ addLePow_5 h.two_le _

theorem powLeS_4 : 100 * T ^ 2 ≤ S := by
  rw [h.scale]; exact le_self_pow₀ (by nlinarith [h.two_le]) (by omega)

theorem oneLeS : 1 ≤ S := by nlinarith [h.powLeS_4, h.two_le]

theorem tLeS : T ≤ S := by nlinarith [h.powLeS_4, h.two_le]

theorem sLeLam : S ≤ lam ^ (9 * (c + 1)) :=
  h.setoidBound.trans (pow_le_pow_left₀ (by linarith [h.two_le]) h.tLeLam _)

theorem mulLeLam_7 : hi * S ≤ lam ^ (9 * (c + 1) + 2) := by
  rw [pow_add, mul_comm]
  exact mul_le_mul h.sLeLam h.hiLeLam_2 (by linarith [h.oneLeHi]) (pow_nonneg (by linarith [h.lamBound_52]) _)

theorem oneLeMul_2 : 1 ≤ hi * S := by nlinarith [h.oneLeHi, h.oneLeS]

theorem lamBound_42 : lam ≤ lam ^ eeInProof c :=
  le_self_pow₀ (by linarith [h.lamBound_52]) (by have := oneBound_80 c; omega)

theorem powLeLam_2 : ((hi * S) ^ 50) ^ 1000 ≤ lam ^ eeInProof c := by
  rw [← pow_mul]
  exact powBoundInProof_928 (by linarith [h.lamBound_52]) (by linarith [h.oneLeMul_2]) h.mulLeLam_7
    (mBound_21 c (A := 550000) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem powBoundInProof_247 : S ^ 50 ≤ (hi * S) ^ 50 :=
  pow_le_pow_left₀ (by linarith [h.oneLeS]) (by nlinarith [h.oneLeHi, h.oneLeS]) 50

theorem powBoundInProof_518 : S ^ c ≤ T ^ eeInProof c :=
  powBoundInProof_928 h.oneBound_69 (by linarith [h.oneLeS]) h.setoidBound (mBound_21 c (A := 9) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem powLeExp_6 : (S * hi / lo) ^ c ≤ lo := by
  have h1 : S * hi / lo ≤ 2 * S := by
    rw [div_le_iff₀ h.valuePos_9]
    nlinarith [mul_le_mul_of_nonneg_left h.hiLtMul.le (by linarith [h.oneLeS] : (0 : ℝ) ≤ S)]
  have hPowEqPolynomial : (0 : ℝ) ≤ T ^ (9 * (c + 1)) := pow_nonneg (by linarith [h.two_le]) _
  have h2 : 2 * S ≤ T ^ (9 * (c + 1) + 1) := by
    rw [pow_succ]; nlinarith [h.setoidBound, h.two_le]
  have h0 : 0 ≤ S * hi / lo :=
    div_nonneg (mul_nonneg (by linarith [h.oneLeS]) (by linarith [h.oneLeHi])) h.valuePos_9.le
  have h3 : (S * hi / lo) ^ c ≤ T ^ ((9 * (c + 1) + 1) * c) :=
    powBoundInProof_928 h.oneBound_69 h0 (h1.trans h2) le_rfl
  have h4 : 2 * T ^ ((9 * (c + 1) + 1) * c) ≤ T ^ eeInProof c :=
    powBoundInProof_202 h.two_le (mBound_21 c (A := 10) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith [h.hLamLtLo, h.pow_le, h.lamBound_52]

theorem powLeLam_5 : 2 * (hi * S) ^ c ≤ lam ^ eeInProof c := by
  have h1 : (hi * S) ^ c ≤ lam ^ ((9 * (c + 1) + 2) * c) :=
    powBoundInProof_928 (by linarith [h.lamBound_52]) (by linarith [h.oneLeMul_2]) h.mulLeLam_7 le_rfl
  have h2 : 2 * lam ^ ((9 * (c + 1) + 2) * c) ≤ lam ^ eeInProof c :=
    powBoundInProof_202 h.lamBound_52 (mBound_21 c (A := 11) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith

theorem powLeLam_6 : (hi * S) ^ c ≤ lam ^ eeInProof c := by
  have := h.powLeLam_5
  have : 0 ≤ (hi * S) ^ c := pow_nonneg (by linarith [h.oneLeMul_2]) c
  linarith

theorem powLeLam_3 : 4 * S ^ 20 ≤ lam ^ eeInProof c := by
  have h1 : S ^ 20 ≤ T ^ (9 * (c + 1) * 20) :=
    powBoundInProof_928 h.oneBound_69 (by linarith [h.oneLeS]) h.setoidBound le_rfl
  have h4 : (4 : ℝ) ≤ T ^ 2 := by nlinarith [h.two_le]
  have h2 : 4 * S ^ 20 ≤ T ^ (9 * (c + 1) * 20 + 2) := by
    rw [pow_add, mul_comm]
    exact mul_le_mul h1 h4 (by norm_num) (pow_nonneg (by linarith [h.two_le]) _)
  have h3 : T ^ (9 * (c + 1) * 20 + 2) ≤ T ^ eeInProof c :=
    pow_le_pow_right₀ h.oneBound_69 (mBound_26 c (A := 182) (by norm_num) (by omega))
  linarith [h.pow_le, h.lamBound_42]

theorem sqrtBound_4 : S ^ 3 + 1 ≤ T ^ eeInProof c := by
  have h1 : S ^ 3 ≤ T ^ (9 * (c + 1) * 3) :=
    powBoundInProof_928 h.oneBound_69 (by linarith [h.oneLeS]) h.setoidBound le_rfl
  have h0 : 1 ≤ S ^ 3 := one_le_pow₀ h.oneLeS
  have h2 : 2 * T ^ (9 * (c + 1) * 3) ≤ T ^ eeInProof c :=
    powBoundInProof_202 h.two_le (mBound_26 c (A := 28) (by norm_num) (by omega))
  linarith

theorem powLeS_2 : (100 * T ^ 2) ^ c ≤ S := by
  rw [h.scale]; exact pow_le_pow_right₀ (by nlinarith [h.two_le]) (by omega)

theorem exceptionalLeLogHeight : hi * (100 * T ^ 2) ^ c + S ^ 30 ≤ lam * T ^ eeInProof c := by
  have h1 : S ^ 30 ≤ T ^ (9 * (c + 1) * 30) :=
    powBoundInProof_928 h.oneBound_69 (by linarith [h.oneLeS]) h.setoidBound le_rfl
  have h2 : 2 * T ^ (9 * (c + 1) * 30) ≤ T ^ eeInProof c :=
    powBoundInProof_202 h.two_le (mBound_26 c (A := 271) (by norm_num) (by omega))
  have hPowLeA : S ≤ S ^ 30 := le_self_pow₀ h.oneLeS (by norm_num)
  have hS0 : 0 ≤ S ^ 30 := by positivity
  have a1 : hi * (100 * T ^ 2) ^ c ≤ hi * S ^ 30 :=
    mul_le_mul_of_nonneg_left (h.powLeS_2.trans hPowLeA) (by linarith [h.oneLeHi])
  have a2 : hi * S ^ 30 ≤ 1.09 * lam * S ^ 30 := mul_le_mul_of_nonneg_right h.hi_lt.le hS0
  have a3 : lam * (2 * S ^ 30) ≤ lam * T ^ eeInProof c :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.lamBound_52])
  nlinarith [h.lamBound_52]

theorem powBoundInProof_216 : hi * (100 * T ^ 2) ^ c ≤ (hi * S) ^ 50 :=
  (mul_le_mul_of_nonneg_left h.powLeS_2 (by linarith [h.oneLeHi])).trans
    (le_self_pow₀ h.oneLeMul_2 (by norm_num))

theorem logLeT : Real.log lam ≤ T :=
  (Real.log_le_iff_le_exp (by linarith [h.lamBound_52])).2 h.lamLeExp

theorem containsSpecialLinear : 10 ^ 5 ≤ T := by
  have h2 : (2 : ℝ) ^ eeInProof c ≤ lam := (pow_le_pow_left₀ (by norm_num) h.two_le _).trans h.pow_le
  have h3 : (eeInProof c : ℝ) * Real.log 2 ≤ Real.log lam := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
  have h4 : (10 : ℝ) ^ 6 ≤ eeInProof c := by
    have : 10 ^ 6 ≤ eeInProof c := mBound_21 c le_rfl (Nat.le_mul_of_pos_right _ (by positivity))
    exact_mod_cast this
  have h5 := Real.log_two_gt_d9
  have h6Impl : (10 : ℝ) ^ 6 * 0.6931471803 ≤ (eeInProof c : ℝ) * Real.log 2 :=
    mul_le_mul h4 h5.le (by norm_num) (by positivity)
  linarith [h.logLeT]

theorem logLeS_2 : Real.log ((hi * S) ^ 50) ≤ S := by
  have coefficientNormInProof_3 := h.containsSpecialLinear
  have hS := h.powLeS_4
  rw [Real.log_pow, Real.log_mul (by linarith [h.oneLeHi]) (by linarith [h.oneLeS])]
  have h1 : Real.log hi ≤ 1 + T := by
    have e : Real.log hi ≤ Real.log (2 * lam) := Real.log_le_log (by linarith [h.oneLeHi]) h.hiLeLam
    rw [Real.log_mul (by norm_num) (by linarith [h.lamBound_52])] at e
    linarith [h.logLeT, Real.log_two_lt_d9]
  have hSp : 0 < S := by linarith [h.oneLeS]
  have h2 : Real.log S ≤ 2 * Real.sqrt S := by
    have e := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hSp)
    rw [Real.log_sqrt hSp.le] at e
    linarith
  have h3 : (200 : ℝ) ≤ Real.sqrt S := by
    rw [Real.le_sqrt (by norm_num) hSp.le]; nlinarith
  have h4 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hSp.le
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (Real.sqrt_nonneg S), mul_nonneg (sub_nonneg.2 coefficientNormInProof_3) (by linarith : (0 : ℝ) ≤ T)]

theorem logLeMax : Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S ≤ 1 / (4 * T) := by
  have coefficientNormInProof_3 := h.containsSpecialLinear
  have hS := h.powLeS_4
  have hT0Impl : 0 < T := by linarith
  have a : 1 / S ≤ (100 * T ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ (by positivity) hS
  have b : Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) ≤ 1 / (5 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (1 / (5 * T)) ^ 2 = 4 * (100 * T ^ 2)⁻¹ := by field_simp; ring
    rw [e]
    have : (0 : ℝ) ≤ (100 * T ^ 2)⁻¹ := by positivity
    linarith
  have c' : 1 / S ≤ 1 / (20 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have e : 1 / (5 * T) + 1 / (20 * T) = 1 / (4 * T) := by field_simp; ring
  linarith

theorem powLeS0 : 4 * toFunToLex (2 * (T ^ 4)⁻¹) T ≤ 1 / (2 * T) := by
  have coefficientNormInProof_3 := h.containsSpecialLinear
  have hT0Impl : 0 < T := by linarith
  unfold toFunToLex
  have r : (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ 2 * (T ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
      calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul hT0Impl.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  have k : Real.sqrt (3 * (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + 2 * (T ^ 4)⁻¹ * T) ≤ 1 / (8 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e3Impl : 2 * (T ^ 4)⁻¹ * T = 2 * (T ^ 3)⁻¹ := by field_simp
    have e4 : (1 / (8 * T)) ^ 2 = 8 * (T ^ 3)⁻¹ * (T / 512) := by field_simp; ring
    rw [e3Impl, e4]
    have h6Impl : (1 : ℝ) ≤ T / 512 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have h7 : (0 : ℝ) ≤ (T ^ 3)⁻¹ := by positivity
    nlinarith
  have e : 4 * (1 / (8 * T)) = 1 / (2 * T) := by field_simp; ring
  linarith

theorem cardLePow_2 : rankLeMinpoly S ≤ (T ^ 4)⁻¹ := by
  unfold rankLeMinpoly
  rw [inv_pow]
  have hT0Impl : 0 < T := by linarith [h.two_le]
  refine inv_anti₀ (by positivity) ?_
  calc T ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ hT0Impl.le h.tLeS 4
    _ ≤ S ^ 20 := pow_le_pow_right₀ h.oneLeS (by norm_num)

theorem powBoundInProof_236 : (T ^ 4)⁻¹ ≤ 1 / 4 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  have := pow_le_pow_left₀ (by norm_num) h.two_le 4
  linarith

theorem powBoundInProof_227 : (T ^ eeInProof c)⁻¹ ≤ (S ^ c)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith [h.oneLeS]) c) h.powBoundInProof_518

end DataImpl

end ZeroFreeHalfPlane.HiLtInvRpowTheory
