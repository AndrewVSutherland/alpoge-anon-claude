module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.MulLeMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvLogAbsTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

def ElimNeZeroCondition_8 : Prop :=
  ∀ C' : ℝ, ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {q₁ elimInProof_9 q₂ : ℕ} [NeZero q₁] [NeZero elimInProof_9] [NeZero q₂],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ elimInProof_9 → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z →
    ∃ Q₂ Q FixMemMvPolynomialSymplecticGroup : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < FixMemMvPolynomialSymplecticGroup ∧
      4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup ∧ h * sc.T ^ 2 * Q₂ ≤ Q ∧ sc.T ^ C' * elimInProof_9 ≤ Q ∧
      10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ ∧
      envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup ∧ Real.log FixMemMvPolynomialSymplecticGroup + Real.log h + 40 * Real.log sc.T ≤ US ∧ Real.log FixMemMvPolynomialSymplecticGroup ≤ US ∧
      2 * Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log elimInProof_9 ∧ envInProof ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      envInProof ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      ∀ [NeZero FixMemMvPolynomialSymplecticGroup], Nonempty (∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η))

private theorem powLeExp_36 {T Θ : ℝ} (hT : 1 ≤ T) (hLogBound_37 : Real.log T ≤ Θ) (k : ℕ) :
    T ^ k ≤ Real.exp (k * Θ) := by
  rw [← Real.exp_log (by linarith : (0 : ℝ) < T), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLogBound_37 k.cast_nonneg)

private theorem expPos_24 {x : ℝ} (hx : 0 ≤ x) :
    0 < ⌈Real.exp x⌉₊ ∧ Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) ∧ (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) ∧
      x ≤ Real.log ⌈Real.exp x⌉₊ ∧ Real.log ⌈Real.exp x⌉₊ ≤ x + 1 := by
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hlo : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hhi : (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1) := by
    have h := Nat.ceil_lt_add_one (Real.exp_pos x).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_add]
    nlinarith
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := lt_of_lt_of_le (Real.exp_pos x) hlo
  refine ⟨by exact_mod_cast hpos, hlo, hhi, ?_, ?_⟩
  · exact (Real.le_log_iff_exp_le hpos).mpr hlo
  · exact (Real.log_le_iff_le_exp hpos).mpr hhi

private theorem powLeMul_58 {T u Θ h τ Y Q : ℝ} {n : ℕ} (hT : 1 ≤ T) (hLogBound_37 : Real.log T ≤ Θ)
    (hY : Y ^ n ≤ Real.exp Θ) (hh : 0 < h) (hHLeExp : h ≤ Real.exp u) (hτ : h⁻¹ ≤ τ) (hu : 100 ≤ u)
    (hMulLeU : 100 * Θ ≤ u) (hQ : Real.exp (3 * u) ≤ Q) : 10 * Y ^ n * T ^ 2 ≤ τ * Q := by
  have hL0Impl : 0 ≤ Real.log T := Real.log_nonneg hT
  have hFrameIdentity_4 : 0 ≤ Θ := le_trans hL0Impl hLogBound_37
  have hT' := powLeExp_36 hT hLogBound_37 2
  have h10Impl : (10 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hA : 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := by
    calc 10 * Y ^ n * T ^ 2 ≤ 10 * Real.exp Θ * T ^ 2 := by gcongr
      _ ≤ Real.exp 3 * Real.exp Θ * Real.exp ((2 : ℕ) * Θ) := by gcongr
      _ = Real.exp (3 + Θ + (2 : ℕ) * Θ) := by simp only [Real.exp_add]
      _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)
  have hinv : Real.exp (-u) ≤ h⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ hh hHLeExp
  have hAevalGtElim : 0 ≤ Q := le_trans (Real.exp_pos _).le hQ
  calc 10 * Y ^ n * T ^ 2 ≤ Real.exp (2 * u) := hA
    _ = Real.exp (-u) * Real.exp (3 * u) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ h⁻¹ * Q := by gcongr
    _ ≤ τ * Q := mul_le_mul_of_nonneg_right hτ hAevalGtElim

private theorem powLeExp_45 (k : ℕ) : (4 : ℝ) ^ k ≤ Real.exp (2 * k) := by
  have h1 := Real.add_one_le_exp (1 : ℝ)
  have e2 : (4 : ℝ) ≤ Real.exp 2 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos 1).le
  calc (4 : ℝ) ^ k ≤ Real.exp 2 ^ k := pow_le_pow_left₀ (by norm_num) e2 k
    _ = Real.exp (2 * k) := by rw [← Real.exp_nat_mul, mul_comm]

private theorem powLeExp_44 {T u Θ Q : ℝ} {r' : ℕ} (hT : 1 ≤ T) (hLogBound_37 : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (hMulLeU : 100 * Θ ≤ u) (hr' : (r' : ℝ) ≤ Θ) (hAevalGtElim : 0 ≤ Q) (hQ : Q ≤ Real.exp (6 * u + 1)) :
    (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q ≤ Real.exp (8 * u) := by
  have h4 := powLeExp_45 r'
  have hr1 : (r' : ℝ) + 1 ≤ Real.exp r' := by linarith [Real.add_one_le_exp (r' : ℝ)]
  have hT' := powLeExp_36 hT hLogBound_37 10
  calc (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * Q
      ≤ Real.exp (2 * r') * Real.exp r' * Real.exp ((10 : ℕ) * Θ) * Real.exp (6 * u + 1) := by
        gcongr
    _ = Real.exp (2 * r' + r' + (10 : ℕ) * Θ + (6 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (8 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

private theorem powLeExp_42 {T u Θ h Q : ℝ} (hT : 1 ≤ T) (hLogBound_37 : Real.log T ≤ Θ) (hu : 100 ≤ u)
    (hMulLeU : 100 * Θ ≤ u) (hHLeExp : h ≤ Real.exp u) (hAevalGtElim : 0 ≤ Q) (hQ : Q ≤ Real.exp (3 * u + 1)) :
    h * T ^ 2 * Q ≤ Real.exp (6 * u) := by
  have hT' := powLeExp_36 hT hLogBound_37 2
  calc h * T ^ 2 * Q ≤ Real.exp u * Real.exp ((2 : ℕ) * Θ) * Real.exp (3 * u + 1) := by gcongr
    _ = Real.exp (u + (2 : ℕ) * Θ + (3 * u + 1)) := by simp only [Real.exp_add]
    _ ≤ Real.exp (6 * u) := Real.exp_le_exp.mpr (by push_cast; linarith)

set_option maxHeartbeats 800000 in
private theorem elimPos_7 {T u Θ h τ Y z U US envInProof zc C' : ℝ} {n r' q₁ elimInProof_9 q₂ : ℕ}
    (hT : 1 ≤ T) (hu : 100 ≤ u) (hMulLeU : 100 * Θ ≤ u) (hLogBound_37 : Real.log T ≤ Θ) (hr' : (r' : ℝ) ≤ Θ)
    (hz : z ≤ Θ) (hUBound_6 : envInProof ≤ u) (hLogLeS_3 : Real.log h ≤ u) (hh : 0 < h) (hτ : h⁻¹ ≤ τ)
    (hY : Y ^ n ≤ Real.exp Θ) (hC : C' * Real.log T ≤ u) (hU : z + 20 * Real.log T + u ^ 2 ≤ U)
    (hUS : U + 30 * Real.log T ≤ US) (hPowIdentity_10 : u ^ 4 = T ^ (1 / 1000 : ℝ)) (hq₁ : 1 ≤ q₁)
    (idealInProof_67 : (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 * elimInProof_9 ≤ q₁) (realInProof_180 : (q₂ : ℝ) * T ^ 10 ≤ elimInProof_9)
    (hZcLeLog_3 : zc ≤ Real.log q₂) (hq₂ : 1 ≤ q₂) (hLogLeZ_4 : Real.log q₁ ≤ z) :
    ∃ Q₂ Q FixMemMvPolynomialSymplecticGroup : ℕ, 0 < Q₂ ∧ 0 < Q ∧ 0 < FixMemMvPolynomialSymplecticGroup ∧
      4 ^ r' * (r' + 1) * T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup ∧ h * T ^ 2 * Q₂ ≤ Q ∧ T ^ C' * elimInProof_9 ≤ Q ∧
      10 * Y ^ n * T ^ 2 ≤ τ * Q ∧ 10 * Y ^ n * T ^ 2 ≤ τ * Q₂ ∧
      envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup ∧ Real.log FixMemMvPolynomialSymplecticGroup + Real.log h + 40 * Real.log T ≤ US ∧ Real.log FixMemMvPolynomialSymplecticGroup ≤ US ∧
      2 * Real.log FixMemMvPolynomialSymplecticGroup ≤ T ^ (1 / 1000 : ℝ) ∧ zc ≤ Real.log elimInProof_9 ∧ envInProof ≤ Real.log Q ∧ zc ≤ Real.log Q₂ ∧
      envInProof ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ US ∧ (q₂ : ℝ) * T ^ 10 ≤ Q₂ := by
  have hL0Impl : 0 ≤ Real.log T := Real.log_nonneg hT
  have hEnv_4 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  have hz0Impl : 0 ≤ z := le_trans (Real.log_nonneg hEnv_4) hLogLeZ_4
  have hFrameIdentity_4 : 0 ≤ Θ := le_trans hz0Impl hz
  have hExpBound_10 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hT
  have hMulEqHsize : (1 : ℝ) ≤ (4 : ℝ) ^ r' * (r' + 1) * T ^ 10 := by
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ r' := one_le_pow₀ (by norm_num)
    have hr1 : (1 : ℝ) ≤ r' + 1 := by linarith [(r'.cast_nonneg : (0 : ℝ) ≤ r')]
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have hElimEqCastPos : (0 : ℝ) ≤ elimInProof_9 := Nat.cast_nonneg _
  have hElimEqLeTrans_5 : (elimInProof_9 : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_left hElimEqCastPos hMulEqHsize) idealInProof_67
  have hDivOneIdentity : (q₁ : ℝ) ≤ Real.exp z := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < q₁)]; exact Real.exp_le_exp.mpr hLogLeZ_4
  have hEnv : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have hElimEqLeTrans_3 : (q₂ : ℝ) ≤ elimInProof_9 := le_trans (le_mul_of_one_le_right (by linarith) hExpBound_10) realInProof_180
  have he : ∀ a b : ℝ, a ≤ b → Real.exp a ≤ Real.exp b := fun a b h => Real.exp_le_exp.mpr h
  have hHLeExp : h ≤ Real.exp u := by rw [← Real.exp_log hh]; exact he _ _ hLogLeS_3
  obtain ⟨hCastPosIdentity_3, hExpEqCastPow, hLogIdentity_26, hExpPos_4, hExpPos_7⟩ := expPos_24 (x := 3 * u) (by linarith)
  obtain ⟨hAevalGtElim, hPosOfNeZeroIdentity, hLogIdentity_16, hExpPos_3, hExpPos_6⟩ := expPos_24 (x := 6 * u) (by linarith)
  obtain ⟨hA0Impl, hLogEqBy_75, hLogEqBy_110, hExpPos_2, hExpPos_5⟩ := expPos_24 (x := 8 * u) (by linarith)
  have hu2 : 10 * u ≤ u ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 10)]
  have hPowIdentity_868 : u ^ 2 ≤ US := by linarith
  refine ⟨⌈Real.exp (3 * u)⌉₊, ⌈Real.exp (6 * u)⌉₊, ⌈Real.exp (8 * u)⌉₊, hCastPosIdentity_3, hAevalGtElim, hA0Impl, ?_, ?_, ?_, ?_, ?_,
    by linarith, ?_, by linarith, ?_, ?_, by linarith, ?_, by linarith, by linarith, ?_⟩
  · exact le_trans (powLeExp_44 hT hLogBound_37 hu hMulLeU hr' (Nat.cast_nonneg _) hLogIdentity_16) hLogEqBy_75
  · exact le_trans (powLeExp_42 hT hLogBound_37 hu hMulLeU hHLeExp (Nat.cast_nonneg _) hLogIdentity_26) hPosOfNeZeroIdentity
  · have hTsubC : T ^ C' ≤ Real.exp u := by
      rw [Real.rpow_def_of_pos (by linarith)]
      exact he _ _ (by linarith [mul_comm (Real.log T) C'])
    calc T ^ C' * (elimInProof_9 : ℝ) ≤ Real.exp u * Real.exp z := by
          gcongr
          exact le_trans hElimEqLeTrans_5 hDivOneIdentity
      _ = Real.exp (u + z) := by rw [Real.exp_add]
      _ ≤ Real.exp (6 * u) := he _ _ (by linarith)
      _ ≤ _ := hPosOfNeZeroIdentity
  · have hLeTransIdentity_75 : Real.exp (3 * u) ≤ (⌈Real.exp (6 * u)⌉₊ : ℝ) := le_trans (he _ _ (by linarith)) hPosOfNeZeroIdentity
    exact powLeMul_58 hT hLogBound_37 hY hh hHLeExp hτ hu hMulLeU hLeTransIdentity_75
  · exact powLeMul_58 hT hLogBound_37 hY hh hHLeExp hτ hu hMulLeU hExpEqCastPow
  · linarith
  · have hPowEqPowLePowRight_214 : u ^ 2 ≤ u ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hu3 : 20 * u ≤ u ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ u) (by linarith : (0 : ℝ) ≤ u - 20)]
    rw [← hPowIdentity_10]
    linarith
  · exact le_trans hZcLeLog_3 (Real.log_le_log (by linarith) hElimEqLeTrans_3)
  · have hl : Real.log q₂ ≤ z :=
      le_trans (Real.log_le_log (by linarith) (le_trans hElimEqLeTrans_3 hElimEqLeTrans_5)) hLogLeZ_4
    linarith
  · calc (q₂ : ℝ) * T ^ 10 ≤ elimInProof_9 := realInProof_180
      _ ≤ Real.exp z := le_trans hElimEqLeTrans_5 hDivOneIdentity
      _ ≤ Real.exp (3 * u) := he _ _ (by linarith)
      _ ≤ _ := hExpEqCastPow

theorem maxElim_2 : ElimNeZeroCondition_8 := by
  intro C'
  refine ⟨max 16000 ⌈C'⌉₊, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc q₁ elimInProof_9 q₂ _ _ _ hN hR idealInProof_67 realInProof_180 elimInProof_188 hZcLeLog_3 hLogLeZ_4
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogBound_37 : Real.log sc.T ≤ Θ := hR.env.logBound_22
  have hLogEqBy_80 : (100 : ℝ) ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T :=
      Real.log_le_log (by positivity) hR.env.subfieldIdentity_2.1
    have h2 : Real.log ((10 : ℝ) ^ 5000) = 5000 * Real.log 10 := by
      rw [Real.log_pow]; norm_num
    have h3 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hLe_50 : (100 : ℝ) ≤ Θ := le_trans hLogEqBy_80 hLogBound_37
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  set u : ℝ := sc.T ^ (1 / 4000 : ℝ) with starProjectionInProof
  have hPowEqPowPos_2 : Θ ^ 4 ≤ u := by
    have hc : 16000 ≤ max 16000 ⌈C'⌉₊ := le_max_left _ _
    have h2 : Θ ^ (16000 : ℕ) ≤ sc.T :=
      le_trans (pow_le_pow_right₀ (by linarith) hc) hR.env.hPowBound_10
    have h3 : (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) = Θ ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4]; norm_num
    calc Θ ^ 4 = (Θ ^ (16000 : ℕ)) ^ (1 / 4000 : ℝ) := h3.symm
      _ ≤ u := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
  have hTBound_3 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowEqMulNonneg : 100 * Θ ≤ Θ ^ 2 := by nlinarith [mul_nonneg hFrameIdentity_4 (sub_nonneg.mpr hLe_50)]
  have hOneDivIdentity_2 : (100 : ℝ) ≤ u := by nlinarith
  have hu2 : u ^ 2 = sc.T ^ (1 / 2000 : ℝ) := by
    rw [starProjectionInProof, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hPowIdentity_10 : u ^ 4 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [starProjectionInProof, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hh : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hR.env.maxBound
  have listHeightLog : (0 : ℝ) < h := by linarith
  have hC : C' * Real.log sc.T ≤ u := by
    have hcCImpl : C' ≤ ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) :=
      le_trans (Nat.le_ceil C') (by exact_mod_cast le_max_right _ _)
    have differentiableOnEqExp : ((max 16000 ⌈C'⌉₊ : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hR.env.maxBound
    have hL0Impl : 0 ≤ Real.log sc.T := by linarith
    nlinarith [hR.logBound_63]
  have hY : sc.Y ^ sc.n ≤ Real.exp Θ := by
    rcases eq_or_ne sc.Y 0 with h0 | h0
    · rw [h0, zero_pow (by have := sc.nBound; omega)]; exact (Real.exp_pos _).le
    · calc sc.Y ^ sc.n ≤ |sc.Y| ^ sc.n := by rw [← abs_pow]; exact le_abs_self _
        _ = Real.exp (sc.n * Real.log sc.Y) := by
          rw [Real.exp_nat_mul, ← Real.log_abs, Real.exp_log (abs_pos.mpr h0)]
        _ ≤ Real.exp Θ := Real.exp_le_exp.mpr hR.env.hLogBound_7
  have hU : z + 20 * Real.log sc.T + u ^ 2 ≤ U := by rw [hu2]; exact hR.arithmeticAllDegreesFormLe
  have hUBound_6 : envInProof ≤ u := le_trans hR.hPowBound_37 (by linarith)
  obtain ⟨Q₂, Q, FixMemMvPolynomialSymplecticGroup, hQ₂, hQ, hOneLeMul_3, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl, h11Impl, h12, h13, depCondition_6, depInProof_131⟩ :=
    elimPos_7 (Y := sc.Y) (n := sc.n) (τ := sc.τ) (C' := C') coefficientNormInProof (by linarith) (by nlinarith) hLogBound_37 hR.realInProof_8 hR.mulLeDim hUBound_6
      (le_trans hR.logBound_63 (by rw [starProjectionInProof])) listHeightLog hR.env.hLe_13 hY hC hU hR.hPowLeSide hPowIdentity_10
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)) idealInProof_67 realInProof_180 hZcLeLog_3 (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₂)) hLogLeZ_4
  refine ⟨Q₂, Q, FixMemMvPolynomialSymplecticGroup, hQ₂, hQ, hOneLeMul_3, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl, h11Impl, h12, h13, depCondition_6, depInProof_131, ?_⟩
  intro _
  exact ⟨fun x => Classical.choice ((hR.logInProof_10 (matrixInProof_93 (β := β) h η k₀ x)
    (matrixLog_5 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 FixMemMvPolynomialSymplecticGroup h6Impl h8Impl)⟩

end ArtinLSeries.CutOutInWeightImpl.EnvLogAbsTheory
