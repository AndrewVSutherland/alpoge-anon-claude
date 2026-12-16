module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.MulLeMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

def NeZeroCondition_4 : Prop :=
  ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q q₁ : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero q₁],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup →
    Real.log FixMemMvPolynomialSymplecticGroup + Real.log h + 40 * Real.log sc.T ≤ US → Real.log q₁ ≤ z →
    ∃ Q₂ realInProof_114 Q₃ : ℕ, ∃ _ : NeZero Q₂, ∃ _ : NeZero realInProof_114, ∃ _ : NeZero Q₃,
      h * sc.T ^ 2 * Q ≤ Q₂ ∧ 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q₂ ≤ realInProof_114 ∧ (q₁ : ℝ) * sc.T ^ 10 ≤ realInProof_114 ∧
      (realInProof_114 : ℝ) * sc.T ^ 10 ≤ Q₃ ∧ envInProof ≤ Real.log realInProof_114 ∧ Real.log realInProof_114 + 10 * Real.log sc.T ≤ US ∧
      Real.log Q₃ ≤ US ∧ Nonempty (∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc realInProof_114 ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) ∧
      Nonempty (∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc Q₃ ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η))

theorem envSubfieldIdentity_2 : NeZeroCondition_4 := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q q₁ _ _ _ hN hR hOneLeMul_3 hl₁ hl₂ lamBoundCBound
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.subfieldIdentity_2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one coefficientNormInProof
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hln2 : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num)
      (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT)
  clear hT
  have hLogEqLogNonneg_117 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hPowEqLeTrans_32 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ coefficientNormInProof (by norm_num : 2 ≤ 2000)) hR.env.maxBound
  have hPowLeL_2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ coefficientNormInProof
  have hh1Impl : 1 ≤ h := le_trans hPowLeL_2 hPowEqLeTrans_32
  have listHeightLog : 0 < h := lt_of_lt_of_le zero_lt_one hh1Impl
  have hLogLeS_3 : 0 ≤ Real.log h := Real.log_nonneg hh1Impl
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  set f : ℝ := 4 ^ artinLSeriesCutOutInWeight β r * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * sc.T ^ 10 with hfdefImpl
  have hf1 : 1 ≤ f :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ _)]))
      hExpBound_10
  have hQ1Impl : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have hOneLeIffNeZeroIdentity_10 : (1 : ℝ) ≤ FixMemMvPolynomialSymplecticGroup := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne FixMemMvPolynomialSymplecticGroup)
  have hq1Impl : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
  have hLogEqBy_74 : Real.log q₁ + 10 * Real.log sc.T ≤ US - 30 * Real.log sc.T := by
    have h1 := hR.arithmeticAllDegreesFormLe
    have h2 := hR.hPowLeSide
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  set x₂ : ℝ := h * sc.T ^ 2 * Q with hx₂
  have hOneLeMulOfOneLeOfOneLeIdentity_3 : 1 ≤ x₂ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hh1Impl hPowLeL_2) hQ1Impl
  set Q₂ : ℕ := ⌈x₂⌉₊ with minInProof_23
  have hLeCeilIdentity_6 : x₂ ≤ Q₂ := Nat.le_ceil _
  have hMulEqCeilLtAddOne_5 : (Q₂ : ℝ) ≤ 2 * x₂ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hNeZeroEqCeilPos_2 : NeZero Q₂ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have hCastPosIdentity_3 : (0 : ℝ) ≤ Q₂ := Nat.cast_nonneg _
  set y : ℝ := max (max (f * Q₂) (q₁ * sc.T ^ 10)) FixMemMvPolynomialSymplecticGroup with hy
  have hy1 : 1 ≤ y := le_trans hOneLeIffNeZeroIdentity_10 (le_max_right _ _)
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  set realInProof_114 : ℕ := ⌈y⌉₊ with envInProof_6
  have hLeCeilIdentity_12 : y ≤ realInProof_114 := Nat.le_ceil _
  have hMulEqCeilLtAddOne_4 : (realInProof_114 : ℝ) ≤ 2 * y := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hNeZeroEqCeilPos_3 : NeZero realInProof_114 := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have hPosOfNeZeroIdentity_8 : (0 : ℝ) < realInProof_114 := lt_of_lt_of_le hy0 hLeCeilIdentity_12
  set x₃ : ℝ := (realInProof_114 : ℝ) * sc.T ^ 10 with hx₃
  have hOneLeMulOfOneLeOfOneLeIdentity_4 : 1 ≤ x₃ := one_le_mul_of_one_le_of_one_le (by linarith) hExpBound_10
  set Q₃ : ℕ := ⌈x₃⌉₊ with envInProof_3
  have hLeCeilIdentity_13 : x₃ ≤ Q₃ := Nat.le_ceil _
  have hMulEqCeilLtAddOne_6 : (Q₃ : ℝ) ≤ 2 * x₃ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hNeZeroEqCeilPos : NeZero Q₃ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  set B : ℝ := US - 30 * Real.log sc.T + Real.log 2 with hB
  have elimDistinctLeAtTop : y ≤ Real.exp B := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      have e1 : f * Q₂ ≤ 2 * h * sc.T ^ 2 * FixMemMvPolynomialSymplecticGroup := by
        calc f * Q₂ ≤ f * (2 * x₂) := mul_le_mul_of_nonneg_left hMulEqCeilLtAddOne_5 (by linarith)
          _ = 2 * h * sc.T ^ 2 * (f * Q) := by rw [hx₂]; ring
          _ ≤ 2 * h * sc.T ^ 2 * FixMemMvPolynomialSymplecticGroup := mul_le_mul_of_nonneg_left hOneLeMul_3 (by positivity)
      have e2 : Real.log (2 * h * sc.T ^ 2 * FixMemMvPolynomialSymplecticGroup) = Real.log 2 + Real.log h + 2 * Real.log sc.T + Real.log FixMemMvPolynomialSymplecticGroup := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; ring
      have e3Impl := Real.log_le_log (by positivity) e1
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      linarith
  have hLogEqBy_9 : Real.log y ≤ B := (Real.log_le_iff_le_exp hy0).2 elimDistinctLeAtTop
  have hLogEqBy_302 : Real.log realInProof_114 ≤ Real.log 2 + B := by
    have := Real.log_le_log hPosOfNeZeroIdentity_8 hMulEqCeilLtAddOne_4
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    linarith
  have hLogEqBy_255 : Real.log Q₃ ≤ Real.log 2 + Real.log realInProof_114 + 10 * Real.log sc.T := by
    have := Real.log_le_log (by positivity) hMulEqCeilLtAddOne_6
    rw [Real.log_mul (by norm_num) (by positivity), hx₃, Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at this
    push_cast at this
    linarith
  have hLeTransIdentity_155 : (FixMemMvPolynomialSymplecticGroup : ℝ) ≤ realInProof_114 := le_trans (le_max_right _ _) hLeCeilIdentity_12
  have hLogEqLogLeLog_51 : envInProof ≤ Real.log realInProof_114 := hl₁.trans (Real.log_le_log (by positivity) hLeTransIdentity_155)
  have hLogIdentity_332 : Real.log realInProof_114 + 10 * Real.log sc.T ≤ US := by linarith
  have hLogIdentity_348 : Real.log Q₃ ≤ US := by linarith
  have hLeTransIdentity_125 : (realInProof_114 : ℝ) ≤ Q₃ := le_trans (le_mul_of_one_le_right (by positivity) hExpBound_10) hLeCeilIdentity_13
  have hLogEqLogLeLog_53 : envInProof ≤ Real.log Q₃ := hLogEqLogLeLog_51.trans (Real.log_le_log hPosOfNeZeroIdentity_8 hLeTransIdentity_125)
  have hEqInProof_41 : ∀ x : SubringOrderExponentTestData Φ β r, Nonempty (w.AtTopMeasureCondition sc realInProof_114 ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) := fun x =>
    (hR.logInProof_10 _ (matrixLog_5 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 realInProof_114 hLogEqLogLeLog_51 (by linarith)
  have hPowEqHalfLeSelf : ∀ x : SubringOrderExponentTestData Φ β r, Nonempty (w.AtTopMeasureCondition sc Q₃ ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) := fun x =>
    (hR.logInProof_10 _ (matrixLog_5 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₃ hLogEqLogLeLog_53 hLogIdentity_348
  refine ⟨Q₂, realInProof_114, Q₃, hNeZeroEqCeilPos_2, hNeZeroEqCeilPos_3, hNeZeroEqCeilPos, hLeCeilIdentity_6, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLeCeilIdentity_12,
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLeCeilIdentity_12, hLeCeilIdentity_13, hLogEqLogLeLog_51, hLogIdentity_332, hLogIdentity_348,
    ⟨fun x => (hEqInProof_41 x).some⟩, ⟨fun x => (hPowEqHalfLeSelf x).some⟩⟩

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2
