module
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

noncomputable section

namespace ArtinLSeries.Base.BaseRpowLeRpowTheory

open ZeroFreeHalfPlane ArtinLSeries

def eeInProof (C₀ : ℝ) : ℕ := 4 * ⌈C₀⌉₊ + 20

def rpowLeOneOfOneLeOfNonpos (C₀ addSubgroupLam : ℝ) : ℝ := |addSubgroupLam| + 4 * C₀ + 19

def sqrtInProof_16 (C₀ C : ℝ) : ℝ := Real.sqrt (2 * C₀ + 10) + 2 * C

def sqrtInProof_19 (C₀ C ϑ B : ℝ) : ℝ := 10 * (sqrtInProof_16 C₀ C + C + 1) * (|B| / ϑ + 1)

def sqrtInProof_13 (C₀ C addSubgroupLam : ℝ) : ℝ := C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam + 1 + sqrtInProof_16 C₀ C ^ 2

def rpowLeOneOfOneLeOfNonpos_2 (C₀ : ℝ) (K : ℕ) : ℕ := 100 * (2 * K + eeInProof C₀ + 5)

def maxSqrt_3 (C₀ C ϑ B : ℝ) : ℝ := max 3 (max (2 * C) (4 * sqrtInProof_19 C₀ C ϑ B ^ 2))

def maxMaxSqrt_4 (C₀ C addSubgroupLam ϑ B : ℝ) : ℝ :=
  max (10 ^ 9) (max ((C + 1) ^ (40 / 7 : ℝ)) (max (maxSqrt_3 C₀ C ϑ B ^ (1 / ϑ)) (4 * C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * 10 ^ 9)))

theorem addBound_275 (C₀ : ℝ) (K : ℕ) : 2500 ≤ rpowLeOneOfOneLeOfNonpos_2 C₀ K ∧ 2 * K + 2 + eeInProof C₀ ≤ rpowLeOneOfOneLeOfNonpos_2 C₀ K := by
  unfold rpowLeOneOfOneLeOfNonpos_2 eeInProof; constructor <;> omega

theorem sqrtPos {C₀ C addSubgroupLam : ℝ} (hC₀ : 0 < C₀) (hC : 0 < C) : 0 < sqrtInProof_13 C₀ C addSubgroupLam := by
  have h3 : 0 < rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam := by unfold rpowLeOneOfOneLeOfNonpos; have := abs_nonneg addSubgroupLam; linarith
  have := mul_pos hC h3
  unfold sqrtInProof_13; nlinarith [sq_nonneg (sqrtInProof_16 C₀ C)]

structure LamLowDepData (C₀ C addSubgroupLam ϑ B : ℝ) (K ce : ℕ) (x : ℝ) (sc : UltrafilterTendstoAtTopRepData) (h ε Θ : ℝ) (n κ subringInProof_13 N : ℕ) : Prop where
  hC₀ : 0 < C₀
  hC : 0 < C
  hValuePos_4 : 0 < ϑ
  hPowLeX : 10 ^ 9 ≤ x
  hxC : C + 1 ≤ x ^ (7 / 40 : ℝ)
  hxK : 4 * C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * 10 ^ 9 ≤ x
  hn3 : 3 ≤ (n : ℝ)
  hnCImpl : 2 * C ≤ n
  hltImpl : 4 * sqrtInProof_19 C₀ C ϑ B ^ 2 ≤ n
  hS : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce (rpowLeOneOfOneLeOfNonpos_2 C₀ K) B x sc h
  hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8))
  hκ : κ = ⌈ε⁻¹ ^ 2⌉₊
  hxn : x ^ ϑ ≤ n
  hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  hXBound : x ≤ Θ
  hPowBound_3 : Θ ^ rpowLeOneOfOneLeOfNonpos_2 C₀ K ≤ sc.T
  hLogBound : Real.log subringInProof_13 ≤ addSubgroupLam * n * Real.log n
  hN1 : 1 ≤ N
  hN2 : Θ ^ (2 * K) ≤ N
  hPowBound_4 : (N : ℝ) ≤ Θ ^ (2 * K + 1)

theorem existsValuePos {C₀ C addSubgroupLam ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h ε Θ : ℝ} {n κ subringInProof_13 N : ℕ}
    (hC₀ : 0 < C₀) (hC : 0 < C) (hValuePos_4 : 0 < ϑ) (hx : maxMaxSqrt_4 C₀ C addSubgroupLam ϑ B ≤ x)
    (hS : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce (rpowLeOneOfOneLeOfNonpos_2 C₀ K) B x sc h) (hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8)))
    (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊) (hxn : x ^ ϑ ≤ n) (hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)) (hXBound : x ≤ Θ)
    (hPowBound_3 : Θ ^ rpowLeOneOfOneLeOfNonpos_2 C₀ K ≤ sc.T) (hLogBound : Real.log subringInProof_13 ≤ addSubgroupLam * n * Real.log n) (hN1 : 1 ≤ N)
    (hN2 : Θ ^ (2 * K) ≤ N) (hPowBound_4 : (N : ℝ) ≤ Θ ^ (2 * K + 1)) :
    LamLowDepData C₀ C addSubgroupLam ϑ B K ce x sc h ε Θ n κ subringInProof_13 N := by
  have h9Impl : (10 : ℝ) ^ 9 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (C + 1) ^ (40 / 7 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : maxSqrt_3 C₀ C ϑ B ^ (1 / ϑ) ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have hPowLeX_3 : 4 * C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * 10 ^ 9 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have hlow0 : 0 ≤ maxSqrt_3 C₀ C ϑ B := le_trans (by norm_num) (le_max_left _ _)
  have hExpIdentity_28 : maxSqrt_3 C₀ C ϑ B ≤ n := by
    have h1 : (maxSqrt_3 C₀ C ϑ B ^ (1 / ϑ)) ^ ϑ ≤ x ^ ϑ :=
      Real.rpow_le_rpow (Real.rpow_nonneg hlow0 _) hx3 hValuePos_4.le
    rw [← Real.rpow_mul hlow0, one_div, inv_mul_cancel₀ hValuePos_4.ne', Real.rpow_one] at h1
    exact h1.trans hxn
  have hcomapImpl : 0 ≤ C + 1 := by linarith
  have hxC : C + 1 ≤ x ^ (7 / 40 : ℝ) := by
    have h1 : ((C + 1) ^ (40 / 7 : ℝ)) ^ (7 / 40 : ℝ) ≤ x ^ (7 / 40 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hcomapImpl _) hx2 (by norm_num)
    rwa [← Real.rpow_mul hcomapImpl, show (40 / 7 : ℝ) * (7 / 40) = 1 by norm_num, Real.rpow_one] at h1
  exact ⟨hC₀, hC, hValuePos_4, h9Impl, hxC, hPowLeX_3, le_trans (le_max_left _ _) hExpIdentity_28,
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hExpIdentity_28,
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hExpIdentity_28, hS, hε, hκ, hxn, hnx, hXBound, hPowBound_3,
    hLogBound, hN1, hN2, hPowBound_4⟩

namespace LamLowDepData

variable {C₀ C addSubgroupLam ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h ε Θ : ℝ} {n κ subringInProof_13 N : ℕ}
  (H : LamLowDepData C₀ C addSubgroupLam ϑ B K ce x sc h ε Θ n κ subringInProof_13 N)
include H

theorem oneLeX : 1 ≤ x := le_trans (by norm_num) H.hPowLeX

theorem xBound_13 : x ≤ sc.T :=
  (le_self_pow₀ H.oneLeX (by have := (addBound_275 C₀ K).1; omega)).trans H.hS.tEqLeSelfPowLe

theorem powBoundInProof_839 : 10 ^ 9 ≤ sc.T := H.hPowLeX.trans H.xBound_13

theorem oneBound_69 : 1 ≤ sc.T := le_trans (by norm_num) H.powBoundInProof_839

theorem oneBound_114 : 1 ≤ Θ := H.oneLeX.trans H.hXBound

theorem oneLeH : 1 ≤ h := (one_le_pow₀ H.oneBound_69).trans H.hS.hPowLeH

theorem nStrictBound : (0 : ℝ) < n := by linarith [H.hn3]

theorem nBound : (1 : ℝ) ≤ n := by linarith [H.hn3]

theorem xBound_15 : (n : ℝ) ≤ x := by
  have := Real.rpow_le_rpow_of_exponent_le H.oneLeX (show (0.95 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at this
  exact H.hnx.trans this

theorem oneLeLog_28 : 1 ≤ Real.log n := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, H.hn3])

theorem logLeN_3 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos H.nStrictBound]

theorem idealBound_16 : (1 : ℝ) ≤ N := by exact_mod_cast H.hN1

theorem valueNonneg_13 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := Real.rpow_nonneg (by linarith [H.oneBound_69]) _

theorem oneBound_59 : ResidueFamilyEstimates.oneInProof sc 9 ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.oneBound_69 (by norm_num)

theorem logBound_34 : Real.log sc.T ≤ |B| / ϑ * Real.log n := by
  have hS := H.hS
  have hT := H.oneBound_69
  have hNeInProof : sc.ω.S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty sc.ω.S with he | hNeInProof
    · have h1 := sc.ω.expLeAdd
      rw [he, Finset.sum_empty] at h1
      norm_num at h1
    · exact hNeInProof
  obtain ⟨P, hP⟩ := hNeInProof
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).1.trans (sc.existsComputableEffectiveCase P hP).2
  have hhT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le H.oneLeH hT
  have h2 : Real.log ((h * sc.T) ^ rpowLeOneOfOneLeOfNonpos_2 C₀ K) ≤ Real.log sc.Y :=
    Real.log_le_log (by positivity) (hS.mulBoundInProof_2.trans hLtOfMulLtMulLeft)
  rw [Real.log_pow] at h2
  have h3 : Real.log sc.T ≤ Real.log (h * sc.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) H.oneLeH)
  have hc : (1 : ℝ) ≤ rpowLeOneOfOneLeOfNonpos_2 C₀ K := by
    have := (addBound_275 C₀ K).1
    exact_mod_cast (show 1 ≤ rpowLeOneOfOneLeOfNonpos_2 C₀ K by omega)
  have h3Impl : Real.log (h * sc.T) ≤ rpowLeOneOfOneLeOfNonpos_2 C₀ K * Real.log (h * sc.T) :=
    le_mul_of_one_le_left (Real.log_nonneg hhT) hc
  have h4 : Real.log sc.T ≤ B * Real.log x := by linarith [hS.hLogBound_5]
  have hx0 : 0 ≤ Real.log x := Real.log_nonneg H.oneLeX
  have h5 : ϑ * Real.log x ≤ Real.log n := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith [H.oneLeX]) ϑ) H.hxn
    rwa [Real.log_rpow (by linarith [H.oneLeX])] at this
  have h6Impl : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hx0
  have hValuePos_4 := H.hValuePos_4
  have h7 : |B| * Real.log x ≤ |B| / ϑ * Real.log n :=
    calc |B| * Real.log x = |B| / ϑ * (ϑ * Real.log x) := by field_simp
      _ ≤ |B| / ϑ * Real.log n := mul_le_mul_of_nonneg_left h5 (div_nonneg (abs_nonneg B) hValuePos_4.le)
  linarith

theorem valuePos_101 : 0 < ε := by rw [H.hε]; exact Real.rpow_pos_of_pos H.nStrictBound _

theorem cardLeOne_2 : ε ≤ 1 := by
  rw [H.hε]; exact Real.rpow_le_one_of_one_le_of_nonpos H.nBound (by linarith [H.hC₀])

theorem oneBound_233 : 1 ≤ ε⁻¹ := (one_le_inv₀ H.valuePos_101).mpr H.cardLeOne_2

theorem powPos_10 : 0 < (n : ℝ) ^ (-C₀) := Real.rpow_pos_of_pos H.nStrictBound _

theorem matrixZModLeOne : (n : ℝ) ^ (-C₀) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.nBound (by linarith [H.hC₀])

theorem powBoundInProof_968 : ((n : ℝ) ^ (-C₀))⁻¹ ≤ (n : ℝ) ^ ⌈C₀⌉₊ := by
  rw [Real.rpow_neg H.nStrictBound.le, inv_inv, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le H.nBound (Nat.le_ceil C₀)

theorem infinitePlaceUnits : ε = ((n : ℝ) ^ (-C₀) / (n : ℝ) ^ 4) ^ 2 := by
  have hn := H.nStrictBound
  have e1 : ((n : ℝ) ^ (-C₀)) ^ 2 = (n : ℝ) ^ (-C₀ * 2) := by
    rw [Real.rpow_mul hn.le, Real.rpow_two]
  have e2 : ((n : ℝ) ^ 4) ^ 2 = (n : ℝ) ^ (8 : ℝ) := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [H.hε, div_pow, e1, e2, ← Real.rpow_sub hn]
  congr 1; ring

theorem logIdentity_117 : Real.log ε⁻¹ = (2 * C₀ + 8) * Real.log n := by
  rw [Real.log_inv, H.hε, Real.log_rpow H.nStrictBound]; ring

theorem powBoundInProof_265 : ε⁻¹ ^ 2 ≤ κ := by rw [H.hκ]; exact Nat.le_ceil _

theorem oneBound_55 : (1 : ℝ) ≤ κ := (one_le_pow₀ H.oneBound_233).trans H.powBoundInProof_265

theorem powBoundInProof_849 : (κ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by
  have h1 : (κ : ℝ) < ε⁻¹ ^ 2 + 1 := by
    rw [H.hκ]; exact Nat.ceil_lt_add_one (by have := H.oneBound_233; positivity)
  have h2 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ H.oneBound_233
  linarith

theorem powBoundInProof_571 : ε⁻¹ ^ 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ eeInProof C₀ := by
  have hr := H.powPos_10
  have hn0Impl : (n : ℝ) ≠ 0 := H.nStrictBound.ne'
  have e : ∀ ρ : ℝ, ρ ≠ 0 → (((ρ / (n : ℝ) ^ 4) ^ 2)⁻¹) ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ρ⁻¹ ^ 4 := by
    intro ρ hρ; field_simp
  have hri : 0 ≤ ((n : ℝ) ^ (-C₀))⁻¹ := inv_nonneg.mpr hr.le
  calc ε⁻¹ ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ((n : ℝ) ^ (-C₀))⁻¹ ^ 4 := by rw [H.infinitePlaceUnits, e _ hr.ne']
    _ ≤ (n : ℝ) ^ 20 * ((n : ℝ) ^ ⌈C₀⌉₊) ^ 4 := by
      gcongr
      exact H.powBoundInProof_968
    _ = (n : ℝ) ^ eeInProof C₀ := by rw [eeInProof, ← pow_mul]; ring

theorem logBound_587 : Real.log ((κ : ℝ) * n) ≤ (4 * C₀ + 18) * Real.log n := by
  have hk1Impl := H.oneBound_55
  have he0 : ε⁻¹ ≠ 0 := inv_ne_zero H.valuePos_101.ne'
  have h1 : Real.log ((κ : ℝ) * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
    Real.log_le_log (mul_pos (by linarith) H.nStrictBound) (mul_le_mul_of_nonneg_right H.powBoundInProof_849 H.nStrictBound.le)
  have e1 : Real.log (2 * ε⁻¹ ^ 2 * n) = Real.log 2 + 2 * Real.log ε⁻¹ + Real.log n := by
    rw [Real.log_mul (mul_ne_zero two_ne_zero (pow_ne_zero 2 he0)) H.nStrictBound.ne',
      Real.log_mul two_ne_zero (pow_ne_zero 2 he0), Real.log_pow]
    push_cast; ring
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith [H.hn3])
  rw [e1, H.logIdentity_117] at h1
  nlinarith

theorem logBound_246 : Real.log subringInProof_13 + n + Real.log ((κ : ℝ) * n) ≤ rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * n * Real.log n := by
  have h1 := H.logBound_587
  have hl := H.oneLeLog_28
  have hn := H.nBound
  have hLogBound : Real.log subringInProof_13 ≤ |addSubgroupLam| * n * Real.log n :=
    H.hLogBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self addSubgroupLam) H.nStrictBound.le)
      (by linarith))
  have a1 : (n : ℝ) ≤ n * Real.log n := by nlinarith
  have a2 : Real.log n ≤ n * Real.log n := by nlinarith
  have a3 : (4 * C₀ + 18) * Real.log n ≤ (4 * C₀ + 18) * (n * Real.log n) :=
    mul_le_mul_of_nonneg_left a2 (by linarith [H.hC₀])
  have e : rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * n * Real.log n =
      |addSubgroupLam| * n * Real.log n + n * Real.log n + (4 * C₀ + 18) * (n * Real.log n) := by
    unfold rpowLeOneOfOneLeOfNonpos; ring
  rw [e]; linarith

end LamLowDepData

end ArtinLSeries.Base.BaseRpowLeRpowTheory
