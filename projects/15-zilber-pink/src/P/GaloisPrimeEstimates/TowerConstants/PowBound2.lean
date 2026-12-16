module
public import P.GaloisPrimeEstimates.TowerConstants.TopLeMGe
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace MGeRevPermApplyTheory

section ExpHalfOneLeFloorIffTheory
variable {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem powLeWd (isLtInProof_6 : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) : S ^ 10 ≤ wd := by
  have hS : (100 : ℝ) ≤ S := isLtInProof_6.powBoundAlgebraMap.1
  have hVrEqExp : 1 ≤ g.expInProof_11 L := by
    unfold TendstoFinsetSumCondition.expInProof_11
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) isLtInProof_6.m_ge
  have h1 : S ^ 10 ≤ S ^ κ := pow_le_pow_right₀ (by linarith) isLtInProof_6.hLe_18
  have h2 : S ^ κ ≤ (S * g.expInProof_11 L) ^ κ :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hVrEqExp) κ
  have h3 : g.β ≤ g.expInProof_8 L := by
    unfold TendstoFinsetSumCondition.expInProof_8
    exact le_mul_of_one_le_right g.hValuePos.le hVrEqExp
  have h4 : g.expInProof_8 L ≤ g.expInProof_8 L * (m : ℝ) ^ (40 * κ + 2) :=
    le_mul_of_one_le_right (g.hValuePos.le.trans h3) (one_le_pow₀ hm1)
  linarith [isLtInProof_6.hExpBound, isLtInProof_6.hLe_7]

theorem powLeQ (isLtInProof_6 : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) {n q : ℕ}
    (hq : LogCondition κ ω m ℓ S wd n q) (ι : Type) [Fintype ι] [DecidableEq ι] :
    MatrixPosCardBitsData ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  have hS : (100 : ℝ) ≤ S := isLtInProof_6.powBoundAlgebraMap.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) isLtInProof_6.m_ge
  have hWLeD := powLeWd isLtInProof_6
  have hX : S ^ 11 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : S ^ 10 ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
      have hWdPos : 0 < wd := lt_of_lt_of_le (by positivity) hWLeD
      have : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left hWdPos.le (one_le_pow₀ hm1)
      linarith
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := le_trans (one_le_pow₀ (by linarith)) hX
  have hBoundedDegreeIdentity : 8 * S ^ 40 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := by
    have h10Impl : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ hX1 isLtInProof_6.hLe_18
    have h11Impl : (S ^ 11) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 :=
      pow_le_pow_left₀ (by positivity) hX 10
    have hPowEqLeTrans_26 : (8 : ℝ) ≤ S ^ 70 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
    have : 8 * S ^ 40 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]
      calc 8 * S ^ 40 ≤ S ^ 70 * S ^ 40 := mul_le_mul_of_nonneg_right hPowEqLeTrans_26 (by positivity)
        _ = S ^ 110 := by ring
    linarith
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [isLtInProof_6.hLe_8]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [isLtInProof_6.hLe_18] : κ ≠ 0)
    linarith [isLtInProof_6.hPowLeM, isLtInProof_6.hLe_8]
  have differentiableOnEqExp : Real.log q ≤ S := by
    have h3 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [isLtInProof_6.hLe_8]) hℓ 2
      nlinarith
    have h4 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [isLtInProof_6.hLe_18])
    linarith [hq.2, isLtInProof_6.hPowLeS]
  have hP : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
    intro P hP
    have := hq.1 P hP
    have hSumMemRange : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    nlinarith
  refine ⟨fun _ => ⟨differentiableOnEqExp, fun P hP' => ?_⟩, hP⟩
  have h8Impl := hP P hP'
  have hSumMemRange : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
  have hPowEqPowLePowRight_114 : S ^ 20 ≤ S ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
  show 4 * (P : ℝ) ^ n * S ^ 20 ≤ q
  have : 4 * (P : ℝ) ^ n * S ^ 20 ≤ 8 * (P : ℝ) ^ n * S ^ 40 := by
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  linarith

theorem logCondition (isLtInProof_6 : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) {κ' n q : ℕ} (hκ : κ' ≤ κ)
    (hq : LogCondition κ ω m ℓ S wd n q) : LogCondition κ' ω m ℓ S wd n q := by
  have hS : (100 : ℝ) ≤ S := isLtInProof_6.powBoundAlgebraMap.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) isLtInProof_6.m_ge
  have hWLeD := powLeWd isLtInProof_6
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have h1 : (1 : ℝ) ≤ wd := le_trans (one_le_pow₀ (by linarith)) hWLeD
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le h2 h1
    nlinarith
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hκ) (by positivity)

theorem logCondition_7 (isLtInProof_6 : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) {q : ℕ}
    (hq : LogCondition κ ω m ℓ S wd (2 * m) q) : LogCondition κ ω m ℓ S wd 1 q := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) isLtInProof_6.m_ge
  have hm : 1 ≤ 2 * m := by
    have : 1 ≤ m := by exact_mod_cast hm1
    omega
  have hS : (100 : ℝ) ≤ S := isLtInProof_6.powBoundAlgebraMap.1
  have hWdPos : 0 < wd := lt_of_lt_of_le (by positivity) (powLeWd isLtInProof_6)
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (le_trans (by norm_num) (ω.naturalInProof P hP))
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hP1 hm)
    (pow_nonneg (by positivity) _)

theorem powBoundInProof_175 (isLtInProof_6 : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) {e : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ ((m : ℝ) ^ 30)⁻¹) :
    (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 3 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S ≤ 1 ∧
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 + 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 *
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e) * (2 * m * ℓ) ≤
        (((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2 := by
  have hx : (10 : ℝ) ^ 6 ≤ m := isLtInProof_6.m_ge
  have hx0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hx
  have hx1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hx
  have hA0Impl : (0 : ℝ) ≤ 2 ^ h := by positivity
  have hA := isLtInProof_6.powBoundInProof_5
  have hPowLeA : (m : ℝ) ^ 30 ≤ S := le_trans (pow_le_pow_right₀ hx1 (by linarith [isLtInProof_6.hLe_18])) isLtInProof_6.hPowLeS
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [isLtInProof_6.hLe_8]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [isLtInProof_6.hLe_18] : κ ≠ 0)
    linarith [isLtInProof_6.hPowLeM, isLtInProof_6.hLe_8]
  have hValueNonneg_25 : 0 ≤ ℓ := by linarith [isLtInProof_6.hLe_8]
  set U : ℝ := ((m : ℝ) ^ 24)⁻¹ with hU
  have hU0Impl : 0 ≤ U := by positivity
  have k1Impl : (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ ≤ 2 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hA
      _ = 2 * U * (m : ℝ) ^ 30 := by rw [hU]; field_simp
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ hA0Impl hA 2
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have k2Impl : ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ ≤ 4 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := hA2
      _ ≤ 4 * (m : ℝ) ^ 14 := by
        have : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 14 := pow_le_pow_right₀ hx1 (by norm_num)
        linarith
      _ = 4 * U * (m : ℝ) ^ 38 := by rw [hU]; field_simp
  have hPowEqBy_212 : ((m : ℝ) ^ 30)⁻¹ ≤ U := by
    rw [hU]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hx1 (by norm_num))
  have k3 : 1 / S ≤ U := by
    rw [one_div]
    exact le_trans (inv_anti₀ (by positivity) hPowLeA) hPowEqBy_212
  have hS0 : 0 ≤ 1 / S := by
    have : (0 : ℝ) < S := lt_of_lt_of_le (by positivity) hPowLeA
    positivity
  have kUImpl : U ≤ 1 / 100 := by
    rw [hU, inv_le_comm₀ (by positivity) (by norm_num)]
    calc ((1 : ℝ) / 100)⁻¹ = 100 := by norm_num
      _ ≤ (m : ℝ) := by linarith
      _ ≤ (m : ℝ) ^ 24 := le_self_pow₀ hx1 (by norm_num)
  have ha0 : 0 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by positivity
  have hb0Impl : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ := by positivity
  have hMulEqOneDiv : 3 / S = 3 * (1 / S) := by ring
  have hPowEqBy_6 : 4 / S = 4 * (1 / S) := by ring
  refine ⟨by linarith, by linarith, by rw [hMulEqOneDiv]; linarith, by rw [hPowEqBy_6]; linarith, ?_⟩
  set E := (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e with hE
  have hPowIdentity_206 : E ≤ 16 * U := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have hE0 : 0 ≤ E := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have hz0Impl : 0 ≤ 2 * (m : ℝ) * ℓ := by positivity
  have hz : 2 * (m : ℝ) * ℓ ≤ 2 * (m : ℝ) * m := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have hB0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 := by positivity
  have step : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 * E * (2 * m * ℓ) ≤
      10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) := by
    have h1 : (((2 : ℝ) ^ h) ^ 2) ^ 2 ≤ ((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hA2 hB0
    have h2 := mul_le_mul h1 hPowIdentity_206 hE0 (by positivity)
    have h3 := mul_le_mul h2 hz hz0Impl (by positivity)
    nlinarith
  have hfinalImpl : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) =
      ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) := by
    rw [hU]; field_simp; norm_num
  have realInProof_44 : 2560000 * ((m : ℝ) ^ 10)⁻¹ ≤ ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 6)
    calc (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := this
      _ = ((m : ℝ) ^ 4)⁻¹ * (m : ℝ) ^ 10 := by field_simp
  have hsq : (((m : ℝ) ^ 2)⁻¹) ^ 2 = ((m : ℝ) ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
  rw [hsq]
  have : ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hB0
  nlinarith

theorem powBoundInProof_153 (isLtInProof_6 : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + 3 * S ^ 30 ≤ G ∧
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + S ^ 31 ≤
        ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3) ∧
      (((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ ω.Λ := by
  have hS : (100 : ℝ) ≤ S := isLtInProof_6.powBoundAlgebraMap.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) isLtInProof_6.m_ge
  have hLogEqLeTrans : (1 : ℝ) ≤ 200 * ℓ := by linarith [isLtInProof_6.hLe_8]
  have hκ := isLtInProof_6.hLe_18
  have hVrEqExp : 1 ≤ g.expInProof_11 L := by
    unfold TendstoFinsetSumCondition.expInProof_11
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
  have hk : S ^ 10 ≤ (k : ℝ) := le_trans (pow_le_pow_right₀ (by linarith) hκ) isLtInProof_6.powLeCur
  have hk1Impl : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ (by linarith)) hk
  have hkS : S ^ 11 ≤ (k : ℝ) * S := by
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ (k : ℝ) * S := mul_le_mul_of_nonneg_right hk (by linarith)
  have hMulEqLeTrans_4 : (1 : ℝ) ≤ (k : ℝ) * S := le_trans (one_le_pow₀ (by linarith)) hkS
  have hβ : S ^ 31 ≤ g.β := by
    have h1 : (S ^ 11) ^ 10 ≤ ((k : ℝ) * S) ^ 10 := pow_le_pow_left₀ (by positivity) hkS 10
    have h2 : ((k : ℝ) * S) ^ 10 ≤ ((k : ℝ) * S) ^ κ := pow_le_pow_right₀ hMulEqLeTrans_4 hκ
    have h3 : ((k : ℝ) * S) ^ κ ≤ (k : ℝ) * ((k : ℝ) * S) ^ κ :=
      le_mul_of_one_le_left (by positivity) hk1Impl
    have h4 : S ^ 31 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [isLtInProof_6.hPowBound_31]
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hj : g.β ≤ g.expInProof_8 L := by
    unfold TendstoFinsetSumCondition.expInProof_8
    exact le_mul_of_one_le_right g.hValuePos.le hVrEqExp
  have hj1 : (1 : ℝ) ≤ g.expInProof_8 L := le_trans hAddBound_15 hj
  have hValuationLeOne_2 : g.expInProof_8 L ≤ wd := le_trans
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)) isLtInProof_6.hLe_7
  have hPowEqOneLePow_14 : S ^ 31 ≤ wd := by linarith
  have hOneLeWd : (1 : ℝ) ≤ wd := by linarith
  have hPowIdentity_48 : (m : ℝ) ^ 12 ≤ wd := by
    have h1 : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ (40 * κ + 2) := pow_le_pow_right₀ hm1 (by omega)
    have h2 : (m : ℝ) ^ (40 * κ + 2) ≤ g.expInProof_8 L * (m : ℝ) ^ (40 * κ + 2) :=
      le_mul_of_one_le_left (by positivity) hj1
    linarith [isLtInProof_6.hLe_7]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    have := pow_le_pow_left₀ (by positivity) isLtInProof_6.powBoundInProof_5 2
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := this
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have hP1 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ hLogEqLeTrans
  have hSubringGtMvPolynomial : (200 * ℓ) ^ κ ≤ (m : ℝ) := isLtInProof_6.hPowLeM
  have hc3 : (11 : ℝ) ≤ (200 * ℓ) ^ 3 := by
    have h4 : (40000 : ℝ) ≤ 200 * ℓ := by linarith [isLtInProof_6.hLe_8]
    have h5 := pow_le_pow_left₀ (by norm_num) h4 3
    norm_num at h5
    linarith
  set A : ℝ := (2 : ℝ) ^ h with hAEqAdd
  set M : ℝ := (m : ℝ) * wd with hMdefImpl
  set polynomialInProof_3 : ℝ := (200 * ℓ) ^ κ with hPolynomialMvPolynomial_12
  have hM1 : wd ≤ M := le_mul_of_one_le_left (by linarith) hm1
  have hClosedBallMembership : 0 ≤ A ^ 2 * m * M * polynomialInProof_3 := by positivity
  have hX1 : A * (A * m * M * polynomialInProof_3) = A ^ 2 * m * M * polynomialInProof_3 := by ring
  have hMvPolynomialEqTotalDegreeX : A * (A * (5 * (m * M) * polynomialInProof_3)) = 5 * (A ^ 2 * m * M * polynomialInProof_3) := by ring
  have hMStrictBound_2 : (1 : ℝ) ≤ m * polynomialInProof_3 := one_le_mul_of_one_le_of_one_le hm1 hP1
  have hPowEqOneLePow_48 : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA1
  have phiInProof_4 : A ^ 2 * M ≤ A ^ 2 * m * M * polynomialInProof_3 := by
    have : A ^ 2 * m * M * polynomialInProof_3 = A ^ 2 * M * (m * polynomialInProof_3) := by ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) hMStrictBound_2
  have extInProof_17 : M ≤ A ^ 2 * m * M * polynomialInProof_3 := le_trans (le_mul_of_one_le_left (by positivity) hPowEqOneLePow_48) phiInProof_4
  have hPowerSeries : S ^ 31 ≤ A ^ 2 * m * M * polynomialInProof_3 := by linarith
  have hXm : A ^ 2 * m * M * polynomialInProof_3 ≤ 4 * (m : ℝ) ^ 15 * wd := by
    have h1 : A ^ 2 * m * M * polynomialInProof_3 ≤ (4 * (m : ℝ) ^ 12) * m * M * m := by
      have hmM : (0 : ℝ) ≤ m * M := by positivity
      calc A ^ 2 * m * M * polynomialInProof_3 = A ^ 2 * (m * M) * polynomialInProof_3 := by ring
        _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) * m := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hA2 hmM)       hSubringGtMvPolynomial (by positivity) (by positivity)
        _ = (4 * (m : ℝ) ^ 12) * m * M * m := by ring
    calc A ^ 2 * m * M * polynomialInProof_3 ≤ (4 * (m : ℝ) ^ 12) * m * M * m := h1
      _ = 4 * (m : ℝ) ^ 15 * wd := by rw [hMdefImpl]; ring
  have hPowEqPowLePowRight_42 : (200 * ℓ) ^ (κ + 3) = polynomialInProof_3 * (200 * ℓ) ^ 3 := by rw [hPolynomialMvPolynomial_12, pow_add]
  refine ⟨?_, ?_, ?_⟩
  ·
    have hG1Impl : 256 * (m : ℝ) ^ 15 * wd ≤ G := by
      have hPowIdentity_11 : (m : ℝ) ^ 7 ≤ wd ^ 3 := by
        have : wd ≤ wd ^ 3 := le_self_pow₀ hOneLeWd (by norm_num)
        have : (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 12 := pow_le_pow_right₀ hm1 (by norm_num)
        linarith
      have : 256 * (m : ℝ) ^ 15 * wd ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
        have e : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by ring
        rw [e]
        have e2 : 256 * (m : ℝ) ^ 15 * wd = 256 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left hPowIdentity_11 (by positivity)
      linarith [isLtInProof_6.hPowLeG_2]
    have hG2Impl : 12 * S ^ 31 ≤ G := by
      have memComplSingletonIff_6 : (12 : ℝ) ≤ S ^ 19 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
      have : 12 * S ^ 31 ≤ S ^ 50 := by
        calc 12 * S ^ 31 ≤ S ^ 19 * S ^ 31 := mul_le_mul_of_nonneg_right memComplSingletonIff_6 (by positivity)
          _ = S ^ 50 := by ring
      linarith [isLtInProof_6.powBoundAlgebraMap.2.1]
    have hPowEqPowLePowRight_63 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [hX1, hMvPolynomialEqTotalDegreeX]
    nlinarith
  ·
    rw [hX1, hMvPolynomialEqTotalDegreeX, hPowEqPowLePowRight_42]
    have : 11 * (A ^ 2 * m * M * polynomialInProof_3) ≤ A ^ 2 * m * M * (polynomialInProof_3 * (200 * ℓ) ^ 3) := by
      have e : A ^ 2 * m * M * (polynomialInProof_3 * (200 * ℓ) ^ 3) = (A ^ 2 * m * M * polynomialInProof_3) * (200 * ℓ) ^ 3 := by ring
      rw [e, mul_comm 11]
      exact mul_le_mul_of_nonneg_left hc3 hClosedBallMembership
    linarith
  ·
    have leMulOfPosLeft_2 : (200 * ℓ) ^ (κ + 3) ≤ (m : ℝ) ^ 2 := by
      have h1 : (200 * ℓ) ^ (κ + 3) ≤ (200 * ℓ) ^ (κ + κ) := pow_le_pow_right₀ hLogEqLeTrans (by omega)
      have h2 : (200 * ℓ) ^ (κ + κ) = polynomialInProof_3 * polynomialInProof_3 := by rw [hPolynomialMvPolynomial_12, pow_add]
      have h3 : polynomialInProof_3 * polynomialInProof_3 ≤ (m : ℝ) * m := mul_le_mul hSubringGtMvPolynomial hSubringGtMvPolynomial (by positivity) (by positivity)
      nlinarith
    have hpr : A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ 4 * (m : ℝ) ^ 16 * wd := by
      calc A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ (4 * (m : ℝ) ^ 12) * m * M * (m : ℝ) ^ 2 := by
            apply mul_le_mul _ leMulOfPosLeft_2 (by positivity) (by positivity)
            have hmM : (0 : ℝ) ≤ m * M := by positivity
            calc A ^ 2 * m * M = A ^ 2 * (m * M) := by ring
              _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) := mul_le_mul_of_nonneg_right hA2 hmM
              _ = (4 * (m : ℝ) ^ 12) * m * M := by ring
        _ = 4 * (m : ℝ) ^ 16 * wd := by rw [hMdefImpl]; ring
    have hPrNePolynomial : 0 ≤ A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) := by positivity
    have hsq : (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ 16 * (m : ℝ) ^ 32 * wd ^ 2 := by
      calc (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ (4 * (m : ℝ) ^ 16 * wd) ^ 2 :=
            pow_le_pow_left₀ hPrNePolynomial hpr 2
        _ = 16 * (m : ℝ) ^ 32 * wd ^ 2 := by ring
    have hZ1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
      have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) hOneLeWd
      nlinarith
    have hZImpl : 16 * (m : ℝ) ^ 32 * wd ^ 2 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 := by
      have hPowEqU : (m : ℝ) ^ 12 ≤ wd ^ 8 := le_trans hPowIdentity_48 (le_self_pow₀ hOneLeWd (by norm_num))
      have hPowEqLeTrans_10 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ (by linarith)
      have e : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 = 4 ^ 10 * ((m : ℝ) ^ 20 * wd ^ 2) * wd ^ 8 * S ^ 10 := by ring
      rw [e]
      have e2 : 16 * (m : ℝ) ^ 32 * wd ^ 2 = 16 * ((m : ℝ) ^ 20 * wd ^ 2) * (m : ℝ) ^ 12 * 1 := by ring
      rw [e2]
      have hb : (0 : ℝ) ≤ (m : ℝ) ^ 20 * wd ^ 2 := by positivity
      apply mul_le_mul _ hPowEqLeTrans_10 (by norm_num) (by positivity)
      apply mul_le_mul _ hPowEqU (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) hb
    have hPowEqLeTrans_11 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ hZ1 hκ
    linarith [isLtInProof_6.hPowBound_24]

end ExpHalfOneLeFloorIffTheory

end MGeRevPermApplyTheory
end ZeroFreeHalfPlane
