module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.BoxTileEstimates.SaturatedSystems.CoefficientNormLeTrans
public import P.BoxTileEstimates.SaturatedSystems.SysCone
public import P.BoxTileEstimates.SaturatedSystems.PowBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.SysMeasurableSumTheory
open ArtinLSeries.FullImpl
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

namespace OneAddMulLePowLogAbsTheory

theorem unfoldSumCongr_4 (g : TendstoFinsetSumCondition) {m : ℕ} (i₀ kl hMap : ℕ) (hK : i₀ + hMap ≤ g.K) (α : matrixInProof_2 1 m) :
    g.LamCondition (CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold CoefficientNets.icoIndicator_3
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases h : i' = i
    · subst h
      rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
      rfl
    · rw [Set.indicator_of_notMem (fun h' => h (ArtinLSeries.FullImpl.ArrowCongrApplyProdCongrApplyTheory.iEqJ_2 h' hμ)),
        Set.indicator_of_notMem (fun h' => h (ArtinLSeries.FullImpl.ArrowCongrApplyProdCongrApplyTheory.iEqJ_2 h' hμ'))]
  · unfold CoefficientNets.icoIndicator_3
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.indicator_of_notMem (hμ i (by have := (Finset.mem_Ico.1 hi).2; omega)), mul_zero]

theorem divLeOneOfLeZeroLe (g : TendstoFinsetSumCondition) {m : ℕ} (i₀ kl hMap : ℕ) (α : matrixInProof_2 1 m) (j : ℕ) (μ : ℝ) :
    CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl hMap α j μ ≤ 1 := by
  unfold CoefficientNets.icoIndicator_3
  have hc : ∀ i, (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
    intro i
    split_ifs
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · simp [h0]
      · refine div_le_one_of_le₀ ?_ (by positivity)
        have h1 : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
        exact h1.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    · exact le_rfl
    · exact zero_le_one
  by_cases hex : ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap), μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hi, hμ⟩ := hex
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
      exact hc i
    · intro b _ hb
      rw [Set.indicator_of_notMem (fun h => hb (ArtinLSeries.FullImpl.ArrowCongrApplyProdCongrApplyTheory.iEqJ_2 h hμ)), mul_zero]
    · intro h
      exact absurd hi h
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => by rw [Set.indicator_of_notMem (hex i hi), mul_zero]]
    exact zero_le_one

theorem powLeExp_30 (Y : ℝ) (n : ℕ) (hn : 1 ≤ n) : Y ^ n ≤ Real.exp (n * Real.log Y) := by
  rcases eq_or_ne Y 0 with h | h
  · subst h
    rw [zero_pow (by omega)]
    exact (Real.exp_pos _).le
  · calc Y ^ n ≤ |Y| ^ n := by rw [← abs_pow]; exact le_abs_self _
      _ = Real.exp (n * Real.log Y) := by
        rw [← Real.log_abs, ← Real.exp_log (pow_pos (abs_pos.2 h) n), Real.log_pow]

end OneAddMulLePowLogAbsTheory

set_option maxHeartbeats 800000 in
theorem logBound_13 (hdropHyp : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ ce D : ℕ, ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ kl : ℕ), kl ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∃ (q q' N₁ R : ℕ) (_ : NeZero q) (_ : NeZero q') (_ : NeZero N₁) (_ : w.AtTopMeasureCondition sc q (rangeIndicator_2 g f))
      (_ : ∀ α : Unit × Fin (m + 1), w.AtTopMeasureCondition sc N₁ (CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))),
      Θ ^ ((D : ℝ) * Θ) ≤ N₁ ∧ (N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ) ≤ q' ∧ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q ∧
      Real.log q ≤ (D + c₂) * Θ ^ 3 ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁ ∧
      (ϖ : ℝ) * sc.G ^ 2 ≤ R ∧ (R : ℝ) ≤ sc.G ^ 3 := by
  refine ⟨0, fun ce D => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hdropHyp ce
  refine ⟨cF + D + 22, fun c hc => ?_⟩
  intro w sc g invLeInv hW hG hByIdentity _ he Θ r m k hm hmkImpl hrn realInProof_61 hΘ hPowBound_3 logInProof_151 logInProof_149 _ ϖ i₀ kl _ hK hϖ f hfnImpl hft
  have hC1Nonneg : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hByIdentity.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have filterInProof_54 := g.hValuePos
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hW.2.2.1
  have hB1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hB0 : 0 < g.β * sc.T := by linarith
  have hLogBound_37 : Real.log sc.T ≤ Θ := by
    have := Real.log_le_log hT0Impl (le_mul_of_one_le_left hT0Impl.le hAddBound_15)
    linarith
  have hτ : g.β⁻¹ ≤ sc.τ := invLeInv.1.2
  have inlInProof_57 : 0 < sc.τ := lt_of_lt_of_le (inv_pos.2 filterInProof_54) hτ
  have hAlgebraMapIdentity_9 : sc.τ⁻¹ ≤ g.β := (inv_le_comm₀ inlInProof_57 filterInProof_54).2 hτ
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hLogEqLogLeLog_5 : Real.log Θ ≤ Θ := (Real.log_le_sub_one_of_pos hFrameIdentity_4).trans (by linarith)
  have hPowEqMulNonneg : Θ ≤ Θ ^ 2 := by nlinarith
  have hPowEqLeTrans : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_left hΘ (sq_nonneg Θ)
    linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hLogEqMulNonneg_12 : (0 : ℝ) ≤ cF := Nat.cast_nonneg cF
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have eB : g.β * sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log hB0]
    exact Real.exp_le_exp.2 logInProof_149
  have eT : sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log hT0Impl]
    exact Real.exp_le_exp.2 hLogBound_37
  have mvPolynomialInProof_12 : sc.Y ^ sc.n ≤ Real.exp Θ :=
    (OneAddMulLePowLogAbsTheory.powLeExp_30 _ _ sc.nBound).trans (Real.exp_le_exp.2 logInProof_151)
  have hPowEqOneLeRpow_5 : 1 ≤ Θ ^ ((D : ℝ) * Θ) := Real.one_le_rpow hOneStrictBound_2 (mul_nonneg hD0 hFrameIdentity_4.le)
  have hDLeMul_2 : (D : ℝ) * Θ ^ 2 ≤ ((D : ℝ) + cF + 2) * Θ ^ 2 := by nlinarith [sq_nonneg Θ]
  have ePImpl : Θ ^ ((D : ℝ) * Θ) ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    rw [Real.rpow_def_of_pos hFrameIdentity_4]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hLogEqLogLeLog_5 (mul_nonneg hD0 hFrameIdentity_4.le)
    linarith
  have hExpEqBy_94 : (g.β * sc.T) ^ cF ≤ Real.exp (cF * Θ) := by
    calc (g.β * sc.T) ^ cF ≤ Real.exp Θ ^ cF := pow_le_pow_left₀ hB0.le eB cF
      _ = Real.exp (cF * Θ) := (Real.exp_nat_mul Θ cF).symm
  have eA : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    have h1 := mul_le_mul mvPolynomialInProof_12 hExpEqBy_94 (pow_nonneg hB0.le _) (Real.exp_pos _).le
    rw [← Real.exp_add] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left hPowEqMulNonneg hLogEqMulNonneg_12
    nlinarith
  have eZ : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ 10 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    have h1 : 10 * sc.Y ^ sc.n * sc.T ≤ 10 * Real.exp Θ * sc.T :=
      mul_le_mul_of_nonneg_right (by linarith) hT0Impl.le
    have h2 : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ 10 * Real.exp Θ * sc.T / sc.τ := div_le_div_of_nonneg_right h1 inlInProof_57.le
    have h3 : 10 * Real.exp Θ * sc.T / sc.τ ≤ 10 * Real.exp Θ * (sc.T * g.β) := by
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAlgebraMapIdentity_9 hT0Impl.le) (by positivity)
    have h4 : sc.T * g.β ≤ Real.exp Θ := by linarith
    have h5 : Real.exp Θ * Real.exp Θ ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg Θ])
    linarith [mul_le_mul_of_nonneg_left h4 (Real.exp_pos Θ).le]
  have hE1 : 1 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := Real.one_le_exp (by positivity)
  have hEE : 1 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := one_le_mul_of_one_le_of_one_le hE1 hE1
  have hM1 : 1 ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) := le_trans hPowEqOneLeRpow_5 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hExpEqBy_12 : max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) ≤ 10 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) :=
    max_le (max_le (by linarith [Real.exp_pos (((D : ℝ) + cF + 2) * Θ ^ 2)]) (by linarith [Real.exp_pos (((D : ℝ) + cF + 2) * Θ ^ 2)])) eZ
  set N₁ : ℕ := ⌈max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)⌉₊ with hN₁
  have hMN : max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) ≤ N₁ := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ N₁ := le_trans hM1 hMN
  have hMaxEqBy_21 : (N₁ : ℝ) ≤ 2 * max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) by linarith)
    linarith
  set q' : ℕ := ⌈(N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ)⌉₊ with hq'
  have hPowEqLeCeil_3 : (N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ) ≤ q' := Nat.le_ceil _
  have hPowEqLeMulOfOneLeRight_8 : (N₁ : ℝ) ≤ N₁ * Θ ^ ((D : ℝ) * Θ) := le_mul_of_one_le_right (by linarith) hPowEqOneLeRpow_5
  have hExpEqBy_100 : (q' : ℝ) ≤ 40 * (Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2)) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ N₁ * Θ ^ ((D : ℝ) * Θ) by linarith)
    have h2 := mul_le_mul (show (N₁ : ℝ) ≤ 20 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) by linarith) ePImpl (by linarith) (by positivity)
    linarith
  set q : ℕ := ⌈(q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10⌉₊ with hq
  have realInProof_54 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q := Nat.le_ceil _
  have hMulEqOneLeMulOfOneLeOfOneLe_12 : (q' : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by
    have h1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have h3 : (1 : ℝ) ≤ 3 ^ r * (r + 1) := one_le_mul_of_one_le_of_one_le h1 (by linarith)
    have h4 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le h3 h2
    have := le_mul_of_one_le_right (Nat.cast_nonneg q' : (0 : ℝ) ≤ q') h4
    linarith
  have hPowEqBy_247 : (q : ℝ) ≤ 2 * ((q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 by linarith)
    linarith
  have hq1Impl : (1 : ℝ) ≤ q := by linarith
  have hALeAdd : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q := by linarith [le_trans (le_max_right _ _) (le_max_left _ _ : _ ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))]
  have hLogBound_45 : (N₁ : ℝ) ≤ q := by linarith
  have proofInProof : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have f1 : (3 : ℝ) ^ r ≤ Real.exp 2 ^ r := pow_le_pow_left₀ (by norm_num) proofInProof r
  have f2 : (r : ℝ) + 1 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have f3Impl : sc.T ^ 10 ≤ Real.exp Θ ^ 10 := pow_le_pow_left₀ hT0Impl.le eT 10
  have m1 := mul_le_mul hExpEqBy_100 f1 (by positivity) (by positivity)
  have prodEqMul := mul_le_mul m1 f2 (by positivity) (by positivity)
  have maxLeMaxRightMap := mul_le_mul prodEqMul f3Impl (by positivity) (by positivity)
  have hXe : Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp 2 ^ r * Real.exp r * Real.exp Θ ^ 10 = Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  have h80 : (80 : ℝ) ≤ Real.exp 7 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 := pow_le_pow_left₀ (by norm_num) h1 7
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    linarith
  have hqe : (q : ℝ) ≤ Real.exp (7 + (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ)) := by
    rw [Real.exp_add, ← hXe]
    have := mul_le_mul_of_nonneg_right h80 (show 0 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp 2 ^ r * Real.exp r * Real.exp Θ ^ 10 by positivity)
    linarith
  have logInProof_150 : Real.log q ≤ 7 + (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ) := by
    have := Real.log_le_log (by linarith) hqe
    rwa [Real.log_exp] at this
  push_cast at logInProof_150
  have hLogEqBy_168 : Real.log q ≤ ((D : ℝ) + (cF + D + 22 : ℕ)) * Θ ^ 3 := by
    push_cast
    have a1 := mul_le_mul_of_nonneg_left hPowEqLeTrans hD0
    have a2 := mul_le_mul_of_nonneg_left hPowEqLeTrans hLogEqMulNonneg_12
    have a3 := mul_nonneg hD0 (sq_nonneg Θ)
    have a4Impl := mul_nonneg hLogEqMulNonneg_12 (sq_nonneg Θ)
    linarith
  have hpowImpl : (2 * c : ℝ) * Θ ^ 3 ≤ Θ ^ c := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) (c - 3)
    have hcast : ((c - 3 : ℕ) : ℝ) = (c : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast, show 1 + (Θ - 1) = Θ by ring] at hb
    have hPowEqLeTrans_5 := mul_le_mul_of_nonneg_left (show (99 : ℝ) ≤ Θ - 1 by linarith) (show (0 : ℝ) ≤ (c : ℝ) - 3 by linarith)
    have hPowEqMulNonneg_4 : (2 * c : ℝ) ≤ Θ ^ (c - 3) := by linarith
    calc (2 * c : ℝ) * Θ ^ 3 ≤ Θ ^ (c - 3) * Θ ^ 3 := mul_le_mul_of_nonneg_right hPowEqMulNonneg_4 (pow_nonneg hFrameIdentity_4.le 3)
      _ = Θ ^ c := by rw [← pow_add]; congr 1; omega
  have hLogEqBy_159 : Real.log q ≤ sc.T := by
    have h1 : ((D : ℝ) + (cF + D + 22 : ℕ)) ≤ 2 * c := by
      have : D + (cF + D + 22) ≤ 2 * c := by omega
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hFrameIdentity_4.le 3)
    linarith
  have hLogBound_38 : Real.log N₁ ≤ sc.T := le_trans (Real.log_le_log (by linarith) hLogBound_45) hLogEqBy_159
  have hq0Impl : q ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < q)).ne'
  have hCastPosIdentity_2 : q' ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < q')).ne'
  have inlInr : N₁ ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < N₁)).ne'
  haveI : NeZero q := ⟨hq0Impl⟩
  haveI : NeZero N₁ := ⟨inlInr⟩
  have hOverEqArithmetic : SubringOrderExponentTestData cF sc g sc.T := ArtinLSeries.FullImpl.MulLeMulOfNonnegLeftCeilMonoTheory.TsubLeTsubRightTsubLeSelfTheory.coefficientNormOneLePow (by omega) hW
  have errInProof_15 : (g.β * sc.T) ^ cF ≤ sc.G := le_trans (pow_le_pow_right₀ hB1 (by omega)) hG
  obtain ⟨J₁⟩ := hF w sc g hOverEqArithmetic errInProof_15 he hτ (rangeIndicator_2 g f) q (ArtinLSeries.SomeEqIffExistsFinSuccTheory.measurableConditionRangeIndicator g f hfnImpl)
    (ArtinLSeries.FullImpl.ArrowCongrApplyProdCongrApplyTheory.unfoldSumCongr_2 g f) (ArtinLSeries.FullImpl.ArrowCongrApplyProdCongrApplyTheory.oneBound_39 g f) hALeAdd hLogEqBy_159
  have hEqInProof_41 : ∀ α : Unit × Fin (m + 1),
      Nonempty (w.AtTopMeasureCondition sc N₁ (CoefficientNets.icoIndicator_3 g (κ := 1) i₀ kl ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))) := fun α =>
    hF w sc g hOverEqArithmetic errInProof_15 he hτ _ N₁ (unfoldMeasurableSum g (by omega) i₀ kl _ _) (OneAddMulLePowLogAbsTheory.unfoldSumCongr_4 g i₀ kl _ hK _)
      (OneAddMulLePowLogAbsTheory.divLeOneOfLeZeroLe g i₀ kl _ _) (by linarith [le_trans (le_max_right _ _) (le_max_left _ _ : _ ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))])
      hLogBound_38
  have hexpImpl : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ g.hValuePos_2.le)) hW.2.1
    exact_mod_cast (show i₀ ≤ g.K by omega)
  have hbasisApply : g.β * sc.T ≤ sc.G := by
    have := pow_le_pow_right₀ hB1 (show 1 ≤ c by omega)
    rw [pow_one] at this
    linarith
  have realInProof_86 : (ϖ : ℝ) ≤ 2 / 5 * sc.G := by
    rw [hϖ]
    have := mul_le_mul_of_nonneg_left hexpImpl filterInProof_54.le
    linarith
  have hG2Impl : 2 ≤ sc.G := by
    have h10Impl : (10 : ℝ) ^ 1 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [pow_one] at h10Impl
    have hExpBound_10 : (10 : ℝ) ≤ sc.T := le_trans h10Impl hByIdentity.1
    have := le_mul_of_one_le_left hT0Impl.le hAddBound_15
    linarith
  have hG3 : sc.G ≤ sc.G ^ 3 := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ sc.G by linarith) (show 1 ≤ 3 by norm_num)
    rwa [pow_one] at this
  have hPowEqBy_390 : (ϖ : ℝ) * sc.G ^ 2 ≤ 2 / 5 * sc.G ^ 3 := by
    have := mul_le_mul_of_nonneg_right realInProof_86 (sq_nonneg sc.G)
    linarith
  have hR := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ϖ * sc.G ^ 2 by positivity)
  refine ⟨q, q', N₁, ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, ⟨hq0Impl⟩, ⟨hCastPosIdentity_2⟩, ⟨inlInr⟩, J₁, fun α => (hEqInProof_41 α).some,
    by linarith [le_trans (le_max_left _ _) (le_max_left (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))], hPowEqLeCeil_3, realInProof_54, hLogEqBy_168, ?_, ?_, Nat.le_ceil _, by linarith⟩
  · have hAevalIdentity_10 : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ q' := by linarith [le_max_right (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)]
    rw [div_le_iff₀ inlInProof_57] at hAevalIdentity_10
    linarith
  · have hZN : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ N₁ := by linarith [le_max_right (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)]
    rw [div_le_iff₀ inlInProof_57] at hZN
    linarith

end ArtinLSeries.FullImpl.SysMeasurableSumTheory
