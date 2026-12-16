module
public import P.ResidueBoxFamilies.OrderReduction.RpowLeOneOfOneLeOfNonposRpowPosOfPos

@[expose] public section

noncomputable section

namespace ArtinLSeries.Base.BaseRpowLeRpowTheory.LamLowDepData

open ZeroFreeHalfPlane ArtinLSeries

variable {C₀ C addSubgroupLam ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h ε Θ : ℝ} {n κ subringInProof_13 N : ℕ}
  (H : LamLowDepData C₀ C addSubgroupLam ϑ B K ce x sc h ε Θ n κ subringInProof_13 N)
include H

theorem subgroupPowLePowRight : FamilyOperations.ElimBoundHRData (h * sc.T ^ 2) sc.T 1 := by
  have hT := H.oneBound_69
  have hPowLeT_3 := H.powBoundInProof_839
  have hh := H.oneLeH
  have hc := (addBound_275 C₀ K).1
  have subgroupInProof_18 : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.hPowLeH
  have hTT : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have hT2Impl : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hh
  refine ⟨by linarith, hPowLeT_3, by linarith, ?_, ?_, le_rfl, ⟨sc.ω, ?_⟩⟩
  · calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right subgroupInProof_18 (by positivity)
  · rw [div_le_one (by linarith)]; exact hT
  · have hhT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh hT
    have hle : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 :=
      calc h * sc.T ^ 2 = 1 * (h * sc.T ^ 2) := by ring
        _ ≤ h * (h * sc.T ^ 2) := mul_le_mul_of_nonneg_right hh (mul_nonneg (by linarith) (sq_nonneg _))
        _ = (h * sc.T) ^ 2 := by ring
    calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 := pow_le_pow_left₀ (by linarith) hle 140
      _ = (h * sc.T) ^ 280 := by ring
      _ ≤ (h * sc.T) ^ rpowLeOneOfOneLeOfNonpos_2 C₀ K := pow_le_pow_right₀ hhT (by omega)
      _ ≤ sc.ω.Λ := H.hS.hPowBound

theorem powBoundInProof_1060 {m : ℕ} (hm : m ≤ rpowLeOneOfOneLeOfNonpos_2 C₀ K) : Θ ^ m ≤ sc.T :=
  (pow_le_pow_right₀ H.oneBound_114 hm).trans H.hPowBound_3

theorem iffKeySubringMembership : Θ ^ K ≤ sc.T := H.powBoundInProof_1060 (by have := (addBound_275 C₀ K).2; omega)

theorem powBoundLe_3 : (N : ℝ) ≤ sc.T := H.hPowBound_4.trans (H.powBoundInProof_1060 (by have := (addBound_275 C₀ K).2; omega))

theorem powBoundInProof_1929 : Θ ^ (2 * K + eeInProof C₀ + 5) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.oneBound_114
  have h0 : 0 ≤ Θ ^ (2 * K + eeInProof C₀ + 5) := by positivity
  have h1 : (Θ ^ (2 * K + eeInProof C₀ + 5)) ^ 100 ≤ sc.T := by
    rw [← pow_mul, mul_comm]; exact H.hPowBound_3
  calc Θ ^ (2 * K + eeInProof C₀ + 5) = ((Θ ^ (2 * K + eeInProof C₀ + 5)) ^ 100) ^ (((100 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
    _ ≤ sc.T ^ (((100 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = sc.T ^ (1 / 100 : ℝ) := by norm_num

theorem mulLePow_46 : (N : ℝ) * 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.oneBound_114
  have hTBound_3 : 2 ≤ Θ := by linarith [H.hPowLeX, H.hXBound]
  calc (N : ℝ) * 2 ≤ Θ ^ (2 * K + 1) * Θ := mul_le_mul H.hPowBound_4 hTBound_3 (by norm_num) (by positivity)
    _ = Θ ^ (2 * K + 2) := by ring
    _ ≤ Θ ^ (2 * K + eeInProof C₀ + 5) := pow_le_pow_right₀ hΘ (by omega)
    _ ≤ _ := H.powBoundInProof_1929

theorem mulLePow_76 : (N : ℝ) * 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  rw [mul_zero]; exact Real.rpow_nonneg (by linarith [H.oneBound_69]) _

theorem maxLePow_13 (A : ℝ) : Θ ^ (-(max A 0)) ≤ x ^ (-A) := by
  have hx := H.oneLeX
  rcases le_total 0 A with hA | hA
  · rw [max_eq_left hA]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) H.hXBound (by linarith)
  · rw [max_eq_right hA, neg_zero, Real.rpow_zero]
    exact Real.one_le_rpow hx (by linarith)

theorem logLePow_29 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log subringInProof_13 + n + Real.log ((κ : ℝ) * n))) ≤
    h * sc.T ^ 2 / 10 ^ 9 := by
  have hn := H.nBound
  have hh := H.oneLeH
  have listHeightLog : (0 : ℝ) ≤ h := by linarith
  have hk := H.oneBound_55
  have hC := H.hC
  have hΘ := H.oneBound_114
  have h3 : 0 < rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam := by unfold rpowLeOneOfOneLeOfNonpos; have := abs_nonneg addSubgroupLam; linarith [H.hC₀]
  have hP : 0 ≤ C * h * ((κ : ℝ) * (n + 1)) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le listHeightLog) (by positivity)) (by positivity)
  have s1 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log subringInProof_13 + n + Real.log ((κ : ℝ) * n))) ≤
      (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * n * n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (H.logBound_246.trans (mul_le_mul_of_nonneg_left H.logLeN_3 (mul_pos h3 H.nStrictBound).le)) hP) (Nat.cast_nonneg N)
  have hpre : 0 ≤ C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * h * N * (n : ℝ) ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le h3.le) listHeightLog) (Nat.cast_nonneg N)) (by positivity)
  have hn1 : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have s2 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * n * n)) ≤
      4 * C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by
    calc (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * n * n))
        = C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * h * N * (n : ℝ) ^ 3 * ((κ : ℝ) * (n + 1)) := by ring
      _ ≤ C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * h * N * (n : ℝ) ^ 3 * ((2 * ε⁻¹ ^ 2) * (2 * n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul H.powBoundInProof_849 hn1 (by positivity) (by positivity)) hpre
      _ = 4 * C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by ring
  have hNLtE : (n : ℝ) ^ eeInProof C₀ ≤ Θ ^ eeInProof C₀ :=
    pow_le_pow_left₀ (by positivity) (H.xBound_15.trans H.hXBound) _
  have s3Impl : (N : ℝ) * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4) ≤ Θ ^ (2 * K + 1 + eeInProof C₀) := by
    rw [pow_add]
    exact mul_le_mul H.hPowBound_4 (H.powBoundInProof_571.trans hNLtE) (by positivity) (by positivity)
  have hxK : 4 * C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * 10 ^ 9 ≤ Θ := H.hxK.trans H.hXBound
  have s4Impl : Θ ^ (2 * K + 1 + eeInProof C₀) * Θ ≤ sc.T := by
    rw [← pow_succ]; exact H.powBoundInProof_1060 (by have := (addBound_275 C₀ K).2; omega)
  have hT := H.oneBound_69
  have hTT : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have hq : 0 ≤ Θ ^ (2 * K + 1 + eeInProof C₀) := by positivity
  have hQ : 0 ≤ 4 * C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * 10 ^ 9 :=
    (mul_pos (mul_pos (mul_pos (by norm_num) hC) h3) (by norm_num)).le
  have cardGt : 4 * C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9 ≤ h * sc.T ^ 2 := by
    calc 4 * C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9
        = h * ((N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * (4 * C * rpowLeOneOfOneLeOfNonpos C₀ addSubgroupLam * 10 ^ 9)) := by ring
      _ ≤ h * (Θ ^ (2 * K + 1 + eeInProof C₀) * Θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul s3Impl hxK hQ hq) listHeightLog
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_left (s4Impl.trans hTT) listHeightLog
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_right (s1.trans s2) (by norm_num)).trans cardGt

theorem logLeH_3 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h := by
  have hT := H.oneBound_69
  have hh := H.oneLeH
  have listHeightLog : (0 : ℝ) ≤ h := by linarith
  have hc := (addBound_275 C₀ K).1
  have isPreconnectedInProof_12 : sc.T ^ 28 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.hPowLeH
  obtain ⟨s, hs0, hSBound_4⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = h :=
    ⟨h ^ ((4 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg listHeightLog _, Real.rpow_inv_natCast_pow listHeightLog (by norm_num)⟩
  have hLe_56 : sc.T ^ 7 ≤ s := by
    have : (sc.T ^ 7) ^ 4 ≤ s ^ 4 := by rw [hSBound_4, ← pow_mul]; exact isPreconnectedInProof_12
    exact (pow_le_pow_iff_left₀ (pow_nonneg (by linarith) 7) hs0 (by norm_num)).mp this
  have hT2Impl : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.hPowLeH
  have hs1 : 1 ≤ s := (one_le_pow₀ hT).trans hLe_56
  have differentiableOnEqExp : Real.log (h * sc.T ^ 2) ≤ 8 * s := by
    have h1 : Real.log (h * sc.T ^ 2) ≤ Real.log (s ^ 8) := by
      apply Real.log_le_log (by positivity)
      calc h * sc.T ^ 2 ≤ h * h := mul_le_mul_of_nonneg_left hT2Impl listHeightLog
        _ = s ^ 8 := by rw [← hSBound_4]; ring
    rw [Real.log_pow] at h1
    have h2 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)]
    push_cast at h1
    linarith
  have hT0Impl : 0 ≤ sc.T ^ 5 := pow_nonneg (by linarith) 5
  have h8Impl : 8 * sc.T ^ 5 ≤ sc.T ^ 6 := by
    have := H.powBoundInProof_839
    calc 8 * sc.T ^ 5 ≤ sc.T * sc.T ^ 5 := mul_le_mul_of_nonneg_right (by linarith) hT0Impl
      _ = sc.T ^ 6 := by ring
  have h21 : sc.T ^ 6 ≤ s ^ 3 :=
    calc sc.T ^ 6 ≤ sc.T ^ 21 := pow_le_pow_right₀ hT (by norm_num)
      _ = (sc.T ^ 7) ^ 3 := by ring
      _ ≤ s ^ 3 := pow_le_pow_left₀ (pow_nonneg (by linarith) 7) hLe_56 3
  calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (8 * s) := mul_le_mul_of_nonneg_left differentiableOnEqExp hT0Impl
    _ = (8 * sc.T ^ 5) * s := by ring
    _ ≤ sc.T ^ 6 * s := mul_le_mul_of_nonneg_right h8Impl hs0
    _ ≤ s ^ 3 * s := mul_le_mul_of_nonneg_right h21 hs0
    _ = h := by rw [← hSBound_4]; ring

end ArtinLSeries.Base.BaseRpowLeRpowTheory.LamLowDepData
