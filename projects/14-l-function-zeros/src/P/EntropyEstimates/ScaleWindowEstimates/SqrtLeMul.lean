module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.InvAntiPowLeOfLeOneTheory.BinEntropyEqNegMulLogAddNegMulLogTheory_2

open ZeroFreeHalfPlane

private lemma negMulLogLeX {X : ℝ} (h1 : X < 1) : Real.negMulLog (1 - X) ≤ X := by
  unfold Real.negMulLog
  have h1x : 0 < 1 - X := by linarith
  have hl2Impl : Real.log (1 - X)⁻¹ ≤ (1 - X)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 h1x)
  rw [Real.log_inv] at hl2Impl
  have hk := mul_le_mul_of_nonneg_left hl2Impl h1x.le
  have e : (1 - X) * ((1 - X)⁻¹ - 1) = X := by
    field_simp
    ring
  nlinarith

private lemma binEntropyLePow_5 {T x : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 * T⁻¹ ^ 10) :
    Real.binEntropy x ≤ 41 * T⁻¹ ^ 9 := by
  have hT0Impl : 0 < T := by linarith
  set t := T⁻¹ with ht
  have ht0Impl : 0 < t := inv_pos.2 hT0Impl
  have htT : t * T = 1 := inv_mul_cancel₀ hT0Impl.ne'
  have ht1Impl : t ≤ 1 / 100 := by nlinarith
  have hLeTransIdentity_27 : t ^ 10 ≤ t ^ 9 * (1 / 100) := by
    have : t ^ 10 = t ^ 9 * t := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left ht1Impl (by positivity)
  have hPowEqLeTrans_27 : t ^ 9 ≤ 1 := pow_le_one₀ ht0Impl.le (by linarith)
  set X := 4 * t ^ 10 with hX
  have hClosedBallMembership : 0 < X := by positivity
  have hX2 : X ≤ 2⁻¹ := by nlinarith
  have hmono : Real.binEntropy x ≤ Real.binEntropy X :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, hx.trans hX2⟩ ⟨hClosedBallMembership.le, hX2⟩ hx
  have hB := negMulLogLeX (X := X) (by linarith)
  have hLogEqLogLeLog : Real.log X = Real.log 4 - 10 * Real.log T := by
    rw [hX, Real.log_mul (by norm_num) (by positivity), Real.log_pow, ht, Real.log_inv]
    push_cast
    ring
  have hLogEqBy_4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hLogBound_37 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos hT0Impl
    linarith
  have hA : Real.negMulLog X ≤ 40 * t ^ 9 := by
    unfold Real.negMulLog
    rw [hLogEqLogLeLog]
    have h1 : -X * (Real.log 4 - 10 * Real.log T) ≤ X * (10 * T) := by
      nlinarith [mul_nonneg hClosedBallMembership.le hLogEqBy_4, mul_le_mul_of_nonneg_left hLogBound_37 hClosedBallMembership.le]
    have h2 : X * (10 * T) = 40 * t ^ 9 * (t * T) := by
      rw [hX]
      ring
    rw [htT, mul_one] at h2
    linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub X] at hmono
  linarith

theorem sqrtLeMul_2 {T e' τ r o l : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e') (he : e' ≤ (T ^ 6)⁻¹) (inlInProof_57 : 0 ≤ τ)
    (hτ : τ ≤ (T ^ 12)⁻¹) (hr0 : 0 ≤ r) (hr : r ≤ (T ^ 10)⁻¹) (ho : o ≤ (T ^ 6)⁻¹) (hAlgebraMapNeZero : 0 ≤ l)
    (hl : l ≤ 2 * T) :
    (70 * e' + 20 * binEntropyBound (2 * r + 2 * τ) (4 * T)) +
        Real.sqrt (2 * o + 2 * (70 * e' + 20 * binEntropyBound (2 * r + 2 * τ) (4 * T)) * Real.sqrt l) ≤
      3 / (8 * T) := by
  have hT0Impl : 0 < T := by linarith
  rw [← inv_pow] at he hτ hr ho
  set t := T⁻¹ with ht
  have ht0Impl : 0 < t := inv_pos.2 hT0Impl
  have htT : t * T = 1 := inv_mul_cancel₀ hT0Impl.ne'
  have ht1Impl : t ≤ 1 / 100 := by nlinarith
  have htle : t ≤ 1 := by linarith
  have nonnegativeIdentity_3 : t ^ 12 ≤ t ^ 10 := pow_le_pow_of_le_one ht0Impl.le htle (by norm_num)
  have hPowEqPowLePowOfLeOne_14 : t ^ 12 ≤ t ^ 9 := pow_le_pow_of_le_one ht0Impl.le htle (by norm_num)
  have hPowEqPowLePowOfLeOne_6 : t ^ 9 ≤ t ^ 8 := pow_le_pow_of_le_one ht0Impl.le htle (by norm_num)
  have hPowEqPowLePowOfLeOne_11 : t ^ 6 ≤ t ^ 4 := pow_le_pow_of_le_one ht0Impl.le htle (by norm_num)
  have mulVecAddMulVecSmul : t ^ 6 ≤ t ^ 4 * (1 / 100) := by
    have h : t ^ 6 ≤ t ^ 5 := pow_le_pow_of_le_one ht0Impl.le htle (by norm_num)
    have : t ^ 5 = t ^ 4 * t := by ring
    have h2 := mul_le_mul_of_nonneg_left ht1Impl (by positivity : (0 : ℝ) ≤ t ^ 4)
    linarith
  have primrecGtPair : t ^ 4 ≤ t * (1 / 100) ^ 3 := by
    have h3 : t ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ ht0Impl.le ht1Impl 3
    have : t ^ 4 = t * t ^ 3 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h3 ht0Impl.le
  have p2 : t ^ 2 ≤ t * (1 / 100) := by
    have : t ^ 2 = t * t := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left ht1Impl ht0Impl.le
  have coreCondition_54 : 3 / (8 * T) = 3 * t / 8 := by
    rw [ht]
    field_simp
  rw [coreCondition_54]
  set x := 2 * r + 2 * τ with hxdef
  have hx0 : 0 ≤ x := by linarith
  have hx : x ≤ 4 * t ^ 10 := by linarith
  set F := binEntropyBound x (4 * T) with hArgIdentity
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hH : Real.binEntropy x ≤ 41 * t ^ 9 := binEntropyLePow_5 hT hx0 hx
  have hxTImpl : x * (4 * T) ≤ 16 * t ^ 9 := by
    have h1 : x * (4 * T) ≤ 4 * t ^ 10 * (4 * T) := mul_le_mul_of_nonneg_right hx (by positivity)
    have h2 : 4 * t ^ 10 * (4 * T) = 16 * t ^ 9 * (t * T) := by ring
    rw [htT, mul_one] at h2
    linarith
  have hMap_2 : F ^ 2 ≤ 57 * t ^ 9 := by
    have hle : F ≤ √(57 * t ^ 9) := by
      rw [hArgIdentity]
      unfold binEntropyBound
      exact Real.sqrt_le_sqrt (by linarith)
    have := pow_le_pow_left₀ hF0 hle 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hF : F ≤ 8 * t ^ 4 := by
    have h : F ^ 2 ≤ (8 * t ^ 4) ^ 2 := by
      have : (8 * t ^ 4) ^ 2 = 64 * t ^ 8 := by ring
      linarith
    exact (pow_le_pow_iff_left₀ hF0 (by positivity) two_ne_zero).1 h
  set ε := 70 * e' + 20 * F with univErase_21
  have hε0 : 0 ≤ ε := by linarith
  have hε : ε ≤ 161 * t ^ 4 := by linarith
  have he2Impl : e' ^ 2 ≤ t ^ 12 := by
    have := pow_le_pow_left₀ he0 he 2
    rw [← pow_mul] at this
    exact this
  have hε2 : ε ^ 2 ≤ 56000 * t ^ 9 := by
    have h : ε ^ 2 ≤ 2 * (70 * e') ^ 2 + 2 * (20 * F) ^ 2 := by
      nlinarith [sq_nonneg (70 * e' - 20 * F)]
    have h1 : 2 * (70 * e') ^ 2 + 2 * (20 * F) ^ 2 = 9800 * e' ^ 2 + 800 * F ^ 2 := by ring
    linarith
  have hSideEqMulNonneg : 0 ≤ √l := Real.sqrt_nonneg _
  have hPresheafIdentity : ε * √l ≤ 335 * t ^ 4 := by
    have h1 : (ε * √l) ^ 2 = ε ^ 2 * l := by rw [mul_pow, Real.sq_sqrt hAlgebraMapNeZero]
    have h2 : ε ^ 2 * l ≤ 56000 * t ^ 9 * (2 * T) :=
      mul_le_mul hε2 hl hAlgebraMapNeZero (by positivity)
    have h3 : 56000 * t ^ 9 * (2 * T) = 112000 * t ^ 8 * (t * T) := by ring
    rw [htT, mul_one] at h3
    have h : (ε * √l) ^ 2 ≤ (335 * t ^ 4) ^ 2 := by
      have : (335 * t ^ 4) ^ 2 = 112225 * t ^ 8 := by ring
      have h8Impl : 0 ≤ t ^ 8 := by positivity
      linarith
    exact (pow_le_pow_iff_left₀ (mul_nonneg hε0 hSideEqMulNonneg) (by positivity) two_ne_zero).1 h
  have hinImpl : 2 * o + 2 * ε * √l ≤ (26 * t ^ 2) ^ 2 := by
    have : (26 * t ^ 2) ^ 2 = 676 * t ^ 4 := by ring
    have h2 : 2 * ε * √l = 2 * (ε * √l) := by ring
    linarith
  have hsq : √(2 * o + 2 * ε * √l) ≤ 26 * t ^ 2 := by
    calc √(2 * o + 2 * ε * √l) ≤ √((26 * t ^ 2) ^ 2) := Real.sqrt_le_sqrt hinImpl
      _ = 26 * t ^ 2 := Real.sqrt_sq (by positivity)
  linarith

end ArtinLSeries.InvAntiPowLeOfLeOneTheory.BinEntropyEqNegMulLogAddNegMulLogTheory_2
