module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.DistLeRangeIoi

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

private theorem iccMembership_15 {A : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.SubringLamCondition m k₀ k₁) {h η : ℝ} (hh : h ≠ 0)
    (hη : η ≠ 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) (hNeInProof : A.of_applyInProof h η j μ ≠ 0) :
    μ ∈ Set.Icc (|h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)))
      (|h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) := by
  set K : ℝ := |(k₀ : ℝ)| + |(k₁ : ℝ)| + 1 with hK
  have hne' : A j (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
    intro h0
    apply hNeInProof
    simp only [MatrixInProof.of_applyInProof, hμ, ↓reduceIte, h0]
  have hk := hA.2.2.2 j _ hne'
  set x := Real.log (μ / h) / η with hx
  have hc1 : ((⌈x⌉ : ℤ) : ℝ) < x + 1 := Int.ceil_lt_add_one x
  have hc2Impl : x ≤ ((⌈x⌉ : ℤ) : ℝ) := Int.le_ceil x
  have hk0Impl : ((k₀ : ℤ) : ℝ) ≤ ((⌈x⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast hk.1
  have hk1Impl : ((⌈x⌉ - 1 : ℤ) : ℝ) < ((k₁ : ℤ) : ℝ) := by exact_mod_cast hk.2
  push_cast at hk0Impl hk1Impl
  have hxK : |x| ≤ K := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (k₀ : ℝ), abs_nonneg (k₁ : ℝ)]
    · linarith [le_abs_self (k₁ : ℝ), abs_nonneg (k₀ : ℝ)]
  have differentiableOnEqExp : Real.log (μ / |h|) = x * η := by
    rw [hx, div_mul_cancel₀ _ hη, ← Real.log_abs (μ / h), abs_div, abs_of_pos hμ]
  have hL : |Real.log (μ / |h|)| ≤ K * |η| := by
    rw [differentiableOnEqExp, abs_mul]
    exact mul_le_mul_of_nonneg_right hxK (abs_nonneg η)
  rw [abs_le] at hL
  have listHeightLog : 0 < |h| := abs_pos.mpr hh
  have hy : 0 < μ / |h| := div_pos hμ listHeightLog
  have h1 : Real.exp (-(K * |η|)) ≤ μ / |h| := by
    rw [← Real.le_log_iff_exp_le hy]; exact hL.1
  have h2 : μ / |h| ≤ Real.exp (K * |η|) := by
    rw [← Real.log_le_iff_le_exp hy]; exact hL.2
  constructor
  · rw [le_div_iff₀ listHeightLog] at h1; linarith
  · rw [div_le_iff₀ listHeightLog] at h2; linarith

private theorem measurableOfApply_2 (A : MatrixInProof) (h η : ℝ) (j : ℕ) : Measurable (A.of_applyInProof h η j) := by
  unfold MatrixInProof.of_applyInProof
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable (fun t : ℤ => A j (t - 1))).comp
    ((((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)).ceil)

private theorem ofApplyIdentity_15 (A : MatrixInProof) {h η : ℝ} (hz : h = 0 ∨ η = 0) (j : ℕ) (μ : ℝ) (hμ : 0 < μ) :
    A.of_applyInProof h η j μ = A j (-1) := by
  unfold MatrixInProof.of_applyInProof
  rw [ite_eq_left_iff.mpr (fun h => absurd hμ h)]
  rcases hz with rfl | rfl <;> simp

private theorem rangeIoiNonneg_6 {A B : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.SubringLamCondition m k₀ k₁) (hB : B.SubringLamCondition m k₀ k₁)
    (h η : ℝ) (n : ℕ) : 0 ≤ ResidueFamilyEstimates.rangeIoi_14 n (A.of_applyInProof h η) (B.of_applyInProof h η) := by
  have hle1 : ∀ (C : MatrixInProof), C.SubringLamCondition m k₀ k₁ → ∀ j μ, (C.of_applyInProof h η j μ : ℝ) ≤ 1 := by
    intro C hC j μ
    unfold MatrixInProof.of_applyInProof
    split_ifs
    · exact_mod_cast hC.2.1 j _
    · simp
  have key : ∀ j, 2 * ∫ μ in Set.Ioi (0 : ℝ), (A.of_applyInProof h η j μ : ℝ) * B.of_applyInProof h η j μ / μ ≤
      (∫ μ in Set.Ioi (0 : ℝ), (A.of_applyInProof h η j μ : ℝ) * A.of_applyInProof h η j μ / μ) +
        ∫ μ in Set.Ioi (0 : ℝ), (B.of_applyInProof h η j μ : ℝ) * B.of_applyInProof h η j μ / μ := by
    intro j
    by_cases hz : h = 0 ∨ η = 0
    · have e : ∀ C D : MatrixInProof, ∫ μ in Set.Ioi (0 : ℝ), (C.of_applyInProof h η j μ : ℝ) * D.of_applyInProof h η j μ / μ =
          ((C j (-1) : ℝ) * D j (-1)) * ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ := by
        intro C D
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
        simp only [ofApplyIdentity_15 C hz j μ hμ, ofApplyIdentity_15 D hz j μ hμ]
        ring
      rw [e A B, e A A, e B B]
      have hI : 0 ≤ ∫ μ in Set.Ioi (0 : ℝ), μ⁻¹ :=
        setIntegral_nonneg measurableSet_Ioi fun μ hμ => inv_nonneg.mpr (le_of_lt hμ)
      nlinarith [mul_nonneg (sq_nonneg ((A j (-1) : ℝ) - B j (-1))) hI]
    · rw [not_or] at hz
      obtain ⟨hh, hη⟩ := hz
      set a0 : ℝ := |h| * Real.exp (-((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|)) with ha0
      set b0Impl : ℝ := |h| * Real.exp ((|(k₀ : ℝ)| + |(k₁ : ℝ)| + 1) * |η|) with hb0Impl
      have hMulPosIdentity_16 : 0 < a0 := mul_pos (abs_pos.mpr hh) (Real.exp_pos _)
      have hint : ∀ C D : MatrixInProof, C.SubringLamCondition m k₀ k₁ → D.SubringLamCondition m k₀ k₁ →
          IntegrableOn (fun μ => (C.of_applyInProof h η j μ : ℝ) * D.of_applyInProof h η j μ / μ) (Set.Ioi 0) := by
        intro C D hC hD
        have hg : Integrable ((Set.Icc a0 b0Impl).indicator fun _ => a0⁻¹) (volume.restrict (Set.Ioi (0 : ℝ))) :=
          ((continuousOn_const (c := a0⁻¹)).integrableOn_Icc.integrable_indicator measurableSet_Icc).restrict
        refine hg.mono' ?_ ?_
        · exact ((((measurableOfApply_2 C h η j).coe_nnreal_real).mul
            ((measurableOfApply_2 D h η j).coe_nnreal_real)).div measurable_id).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioi fun μ hμ => ?_
          have hμ' : (0 : ℝ) < μ := hμ
          by_cases hc : C.of_applyInProof h η j μ = 0
          · simp only [hc, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr hMulPosIdentity_16.le) μ
          · have hmem := iccMembership_15 hC hh hη j μ hμ' hc
            rw [Set.indicator_of_mem hmem]
            have hcnImpl : (0 : ℝ) ≤ C.of_applyInProof h η j μ := NNReal.coe_nonneg _
            have hdn : (0 : ℝ) ≤ D.of_applyInProof h η j μ := NNReal.coe_nonneg _
            have hc1 := hle1 C hC j μ
            have hd1Impl := hle1 D hD j μ
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hcnImpl hdn) hμ'.le)]
            calc (C.of_applyInProof h η j μ : ℝ) * D.of_applyInProof h η j μ / μ ≤ 1 / μ :=
                  div_le_div_of_nonneg_right (by nlinarith) hμ'.le
              _ ≤ 1 / a0 := one_div_le_one_div_of_le hMulPosIdentity_16 hmem.1
              _ = a0⁻¹ := one_div a0
      have hAB := hint A B hA hB
      rw [← integral_add (hint A A hA hA) (hint B B hB hB), ← integral_const_mul]
      refine setIntegral_mono_on (hAB.const_mul 2) ((hint A A hA hA).add (hint B B hB hB))
        measurableSet_Ioi fun μ hμ => ?_
      have hμ' : (0 : ℝ) < μ := hμ
      have e : (A.of_applyInProof h η j μ : ℝ) * A.of_applyInProof h η j μ / μ + (B.of_applyInProof h η j μ : ℝ) * B.of_applyInProof h η j μ / μ -
          2 * ((A.of_applyInProof h η j μ : ℝ) * B.of_applyInProof h η j μ / μ) =
          ((A.of_applyInProof h η j μ : ℝ) - B.of_applyInProof h η j μ) ^ 2 / μ := by
        field_simp
        ring
      have : 0 ≤ ((A.of_applyInProof h η j μ : ℝ) - B.of_applyInProof h η j μ) ^ 2 / μ := div_nonneg (sq_nonneg _) hμ'.le
      linarith
  unfold ResidueFamilyEstimates.rangeIoi_14 rangeIoi
  have hs := Finset.sum_le_sum (s := Finset.range n) fun j _ => key j
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  linarith

private def matrixInProof_871 (A B : MatrixInProof) : MatrixInProof := (1 / 2 : ℝ≥0) • (A + B)

private theorem matrixInProof_819 {A B : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hA : A.SubringLamCondition m k₀ k₁) (hB : B.SubringLamCondition m k₀ k₁) :
    (matrixInProof_871 A B).SubringLamCondition m k₀ k₁ := by
  obtain ⟨hA1, hA2, hA3, frameInProof_4⟩ := hA
  obtain ⟨hB1, hB2, frameInProof_3, frameInProof_8⟩ := hB
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · intro i j hij
    simp only [matrixInProof_871, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hA1 k hij) (hB1 k hij)) (by positivity)
  · simp only [matrixInProof_871, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have h1 := hA2 j k
    have h2 := hB2 j k
    calc (1 / 2 : ℝ≥0) * (A j k + B j k) ≤ (1 / 2 : ℝ≥0) * (1 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = 1 := by norm_num
  · simp [matrixInProof_871, hA3 j k hj, frameInProof_3 j k hj]
  · by_cases ha : A j k = 0
    · have hb : B j k ≠ 0 := by
        intro hb
        apply hNeInProof
        simp [matrixInProof_871, ha, hb]
      exact frameInProof_8 j k hb
    · exact frameInProof_4 j k ha

private theorem matrixEqOfApply_10 (A B : MatrixInProof) (h η : ℝ) :
    (matrixInProof_871 A B).of_applyInProof h η = (1 / 2 : ℝ≥0) • (A.of_applyInProof h η + B.of_applyInProof h η) := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, matrixInProof_871, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem monicIffSum {T lo U : ℝ} {q : ℕ} (hq : q ≠ 0) (hT : (10 : ℝ) ^ 5000 ≤ T)
    (hlo : lo + 30 * Real.log T ≤ U) (hLogLeU : Real.log q + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, Q ≠ 0 ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le one_pos coefficientNormInProof
  have he : Real.exp 1 ≤ T := by
    have : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 := by
      calc (3 : ℝ) ≤ 10 := by norm_num
        _ = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (this.le.trans h3).trans hT
  have hLogBound_37 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0Impl]; exact he
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have hExpBound_10 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ coefficientNormInProof
  set X : ℝ := max (Real.exp lo) ((q : ℝ) * T ^ 10) with hX
  have hX1 : 1 ≤ X := le_trans (one_le_mul_of_one_le_of_one_le hq1Impl hExpBound_10) (le_max_right _ _)
  have hClosedBallMembership : 0 < X := by linarith
  refine ⟨⌈X⌉₊, ?_, ?_, ?_, ?_⟩
  · exact (Nat.ceil_pos.mpr hClosedBallMembership).ne'
  · exact le_trans (le_max_right _ _) (Nat.le_ceil X)
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos lo) (le_max_left _ _)
      _ ≤ Real.log ⌈X⌉₊ := Real.log_le_log hClosedBallMembership (Nat.le_ceil X)
  · have hc : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
      have := Nat.ceil_lt_add_one hClosedBallMembership.le
      linarith
    have hcpos : (0 : ℝ) < ⌈X⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr hClosedBallMembership
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hSumNeZero : Real.log X ≤ max lo (Real.log q + 10 * Real.log T) := by
      rcases le_total (Real.exp lo) ((q : ℝ) * T ^ 10) with hm | hm
      · rw [hX, max_eq_right hm, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        exact le_max_right _ _
      · rw [hX, max_eq_left hm, Real.log_exp]
        exact le_max_left _ _
    calc Real.log ⌈X⌉₊ ≤ Real.log (2 * X) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hClosedBallMembership.ne'
      _ ≤ U := by
        rcases le_total lo (Real.log q + 10 * Real.log T) with hm | hm
        · rw [max_eq_right hm] at hSumNeZero; linarith
        · rw [max_eq_left hm] at hSumNeZero; linarith

private theorem sqrtBound_68 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) :
    Real.sqrt (2 / sc.T + ResidueFamilyEstimates.oneInProof sc 2 ^ 2 / 50) ≤ o₁ sc := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  set u : ℝ := o₁ sc with hu
  have hu0 : 0 ≤ u := by rw [hu, o₁, ResidueFamilyEstimates.oneInProof]; positivity
  have hEquivEqBy : ResidueFamilyEstimates.oneInProof sc 2 ≤ u := by
    rw [hu, o₁, ResidueFamilyEstimates.oneInProof, ResidueFamilyEstimates.oneInProof]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have memComplSingletonIff : 0 ≤ ResidueFamilyEstimates.oneInProof sc 2 := by rw [ResidueFamilyEstimates.oneInProof]; positivity
  have hs : (10 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) hT0Impl.le]
    calc (10 : ℝ) ^ 2 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := hT.1
  have hs0 : 0 < Real.sqrt sc.T := by linarith
  have hu2 : (Real.sqrt sc.T)⁻¹ ≤ u ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hT0Impl.le, hu, o₁, ResidueFamilyEstimates.oneInProof, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hTs : sc.T = Real.sqrt sc.T * Real.sqrt sc.T := (Real.mul_self_sqrt hT0Impl.le).symm
  have hPowEqLeTrans_3 : 2 / sc.T ≤ u ^ 2 / 2 := by
    rw [hTs, div_le_iff₀ (by positivity)]
    have : 2 ≤ u ^ 2 / 2 * Real.sqrt sc.T * Real.sqrt sc.T := by
      have h1 : 1 ≤ u ^ 2 * Real.sqrt sc.T := by
        rw [inv_le_iff_one_le_mul₀ hs0] at hu2
        linarith [mul_comm (u ^ 2) (Real.sqrt sc.T)]
      nlinarith
    linarith
  have hsq : ResidueFamilyEstimates.oneInProof sc 2 ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ memComplSingletonIff hEquivEqBy 2
  calc Real.sqrt (2 / sc.T + ResidueFamilyEstimates.oneInProof sc 2 ^ 2 / 50) ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
    _ = u := Real.sqrt_sq hu0

private theorem sqrtBound_64 {σ : Type} [Fintype σ] {d : σ → ℝ} {ddImpl κ : ℝ} (hd : ∀ α, 0 ≤ d α) (hdd : 0 ≤ ddImpl)
    (hκ : 0 ≤ κ) (hs : ∑ α, d α ≤ Fintype.card σ * ddImpl ^ 2) :
    Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ (ddImpl + κ) * Real.sqrt (Fintype.card σ) := by
  set M : ℝ := (Fintype.card σ : ℝ) with hMdefImpl
  have hM0Impl : 0 ≤ M := Nat.cast_nonneg _
  have hsq : ∀ α, Real.sqrt (d α) ^ 2 = d α := fun α => Real.sq_sqrt (hd α)
  have hcs : (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : σ => (1 : ℝ)) (fun α => Real.sqrt (d α))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsq] at this
    simpa [hMdefImpl] using this
  have hS0 : 0 ≤ ∑ α, Real.sqrt (d α) := Finset.sum_nonneg fun α _ => Real.sqrt_nonneg _
  have hInrMembership : ∑ α, Real.sqrt (d α) ≤ M * ddImpl := by
    have h2 : (∑ α, Real.sqrt (d α)) ^ 2 ≤ (M * ddImpl) ^ 2 := by
      calc (∑ α, Real.sqrt (d α)) ^ 2 ≤ M * ∑ α, d α := hcs
        _ ≤ M * (M * ddImpl ^ 2) := mul_le_mul_of_nonneg_left hs hM0Impl
        _ = (M * ddImpl) ^ 2 := by ring
    nlinarith [h2, hS0, mul_nonneg hM0Impl hdd]
  have hexpImpl : ∑ α, (Real.sqrt (d α) + κ) ^ 2 = ∑ α, d α + 2 * κ * ∑ α, Real.sqrt (d α) + M * κ ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, hsq, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hMdefImpl]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun α _ => by ring
  have hle : ∑ α, (Real.sqrt (d α) + κ) ^ 2 ≤ ((ddImpl + κ) * Real.sqrt M) ^ 2 := by
    rw [hexpImpl, mul_pow, Real.sq_sqrt hM0Impl]
    nlinarith [mul_le_mul_of_nonneg_left hInrMembership (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hκ)]
  calc Real.sqrt (∑ α, (Real.sqrt (d α) + κ) ^ 2) ≤ Real.sqrt (((ddImpl + κ) * Real.sqrt M) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = (ddImpl + κ) * Real.sqrt M := Real.sqrt_sq (mul_nonneg (add_nonneg hdd hκ) (Real.sqrt_nonneg _))

theorem dBound_6 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ realInProof_39 : ℝ}
    (P' : σ → MatrixInProof) (ddImpl : ℝ),
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 ≤ ddImpl → (∀ α, (P' α).SubringLamCondition m k₀ k₁) →
    ∑ α, ResidueFamilyEstimates.rangeIoi_14 sc.n (ofApply h η P α) (ofApply h η P' α) ≤ Fintype.card σ * ddImpl ^ 2 →
    ∀ s : mvPolynomialInProof_2 w sc h η P q D R o ε,
      ∃ s' : mvPolynomialInProof_2 w sc h η P' q D R o (ε + ddImpl + o₁ sc), s'.y = s.y := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ realInProof_39 P' ddImpl hT _ hSup hP hzcImpl _ _ _ _ _ _ _ hLogLeU hLoNonneg_2 _ _
    hUT hdd hP' hsum s
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hlo : lo + 30 * Real.log sc.T ≤ U := by
    have h := hLoNonneg_2
    simp only [Nat.cast_zero, zero_add] at h
    exact h
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hcell : ∀ α, ∃ ζ : NeZeroFamZModCellData w sc (q α) ((P' α).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := fun α =>
    (hSup (P' α) (hP' α)).2 (q α) (hzcImpl α) (by linarith [hLogLeU α])
  choose ζ' hζ' using hcell
  have valuationAlgebraMap_5 : ∀ α, CondSuccCondition (s.ζ α).toFamImpl (ζ' α).toFamImpl
      (Real.sqrt (ResidueFamilyEstimates.rangeIoi_14 sc.n (ofApply h η P α) (ofApply h η P' α)) +
        Real.sqrt (2 / sc.T + ResidueFamilyEstimates.oneInProof sc 2 ^ 2 / 50)) := by
    intro α X hX
    obtain ⟨Q, hAevalGtElim, hQq, hLogEqLeTrans_3, mvPowerSeriesPderiv_2⟩ :=
      monicIffSum (NeZero.ne (q α)) hT.1 hlo (hLogLeU α)
    have : NeZero Q := ⟨hAevalGtElim⟩
    have hLogIdentity_142 : Real.log Q ≤ U + 30 * Real.log sc.T := by linarith
    have hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have hM := hSup (matrixInProof_871 (P α) (P' α)) (matrixInProof_819 (hP α) (hP' α))
    rw [matrixEqOfApply_10] at hM
    obtain ⟨lab_2⟩ := (hSup (P α) (hP α)).1 Q hLogEqLeTrans_3 hLogIdentity_142
    obtain ⟨Jb⟩ := (hSup (P' α) (hP' α)).1 Q hLogEqLeTrans_3 hLogIdentity_142
    obtain ⟨Jm⟩ := hM.1 Q hLogEqLeTrans_3 hLogIdentity_142
    obtain ⟨hMinGt, hPowEqOne⟩ := hM.2 (q α) (hzcImpl α) (by linarith [hLogLeU α])
    exact ResidueFamilyEstimates.distLeRangeIoi hQq hLogLePow_11 hT lab_2 Jb Jm hPowEqOne (s.good α) (hζ' α) hX
  have hpi := CondSuccCondition.productSubmodules (F := fun α => (s.ζ α).toFamImpl) (F' := fun α => (ζ' α).toFamImpl) valuationAlgebraMap_5
  have hd : ∀ α, 0 ≤ ResidueFamilyEstimates.rangeIoi_14 sc.n (ofApply h η P α) (ofApply h η P' α) := fun α =>
    rangeIoiNonneg_6 (hP α) (hP' α) h η sc.n
  have hValueNonneg_22 : 0 ≤ Real.sqrt (2 / sc.T + ResidueFamilyEstimates.oneInProof sc 2 ^ 2 / 50) := Real.sqrt_nonneg _
  have hsq := sqrtBound_64 hd hdd hValueNonneg_22 hsum
  have hκ := sqrtBound_68 hT
  refine ⟨{ ζ := ζ', good := hζ', y := s.y, rat := s.rat, isOpenMemTarget := ?_ }, rfl⟩
  intro X hX
  have h1 := s.isOpenMemTarget X hX
  have h2 := hpi X hX
  have hM0Impl : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  calc dist (s.y.Y X) ((FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y X)
      ≤ dist (s.y.Y X) ((FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y X) +
        dist ((FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y X) ((FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y X) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ) + (ddImpl + Real.sqrt (2 / sc.T + ResidueFamilyEstimates.oneInProof sc 2 ^ 2 / 50)) *
        Real.sqrt (Fintype.card σ) := add_le_add h1 (h2.trans hsq)
    _ ≤ (ε + ddImpl + o₁ sc) * Real.sqrt (Fintype.card σ) := by nlinarith

end ArtinLSeries.CutOutInWeightImpl.LieSubNormalizerClsData
