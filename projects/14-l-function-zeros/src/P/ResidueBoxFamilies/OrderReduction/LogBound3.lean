module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl
public import P.BoxTileEstimates.TiledBoxFamilies.PrimePrimeLogPosTilesData
public import P.ResidueBoxFamilies.OrderReduction.OfApplyMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.CeilMeasurableOfCountableTheory

set_option maxHeartbeats 800000 in
theorem logBound_248 : ∀ c' : ℕ, ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {lo U zc Θ : ℝ} {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4]
    [Nonempty σ] {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    padicAlgCl c Θ sc h η (Fintype.card σ) → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → 1 ≤ Hn →
    ∃ (g : TendstoFinsetSumCondition) (Q : σ → ℕ) (_ : ∀ α, NeZero (Q α)), g.β = h ∧ g.η = η ∧ ParWidthFactorialBoundTestData c' sc g ∧
      (g.β * sc.T) ^ c' ≤ sc.G ∧
      BoxTileEstimates.PrimePrimeLogPosTilesData c' sc g e (ofApply h η (matrixInProof_118 A f)) m 0 k₁.toNat 5 q Q
        (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U ∧
        ∀ z : ℝ, (∀ α', Real.log (q α') ≤ z) → Real.log (Q α) ≤ z + Real.log Hn + 10 * Θ) ∧
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (ofApply h η (matrixInProof_118 A f) α)) := by
  intro c'
  refine ⟨c' + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc Θ σ Pl rInProof_4 _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t hH hMaxEqBy_2 hSup hRangeFilterMembership hlo
    hU hUT hHn
  classical
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have isPreconnectedInProof_12 : 1 ≤ sc.T ^ (c' + 1) := one_le_pow₀ coefficientNormInProof
  have hh1Impl : 1 ≤ h := isPreconnectedInProof_12.trans hMaxEqBy_2.maxBound
  have listHeightLog : 0 < h := by linarith
  have hhT : 1 ≤ h * sc.T := by nlinarith
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hΘ : Real.log sc.T ≤ Θ := hMaxEqBy_2.logBound_22
  have hFrameIdentity_4 : 0 ≤ Θ := hLogEqLogNonneg_5.trans hΘ
  have hPowEqLeMulOfOneLeRight : (h * sc.T) ^ (c' + 1) ≤ sc.lo := hMaxEqBy_2.mulBoundInProof_2
  have hHahnSeriesIdentity : 1 ≤ sc.Y := ((one_le_pow₀ hhT).trans hPowEqLeMulOfOneLeRight).trans (logLe_2 sc)
  have hY0Impl : 0 < sc.Y := by linarith
  have logInProof_166 : (c' : ℝ) * Real.log (h * sc.T) ≤ Θ := by
    have h1 : ((c' + 1 : ℕ) : ℝ) * Real.log (h * sc.T) ≤ Real.log sc.Y := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (hPowEqLeMulOfOneLeRight.trans (logLe_2 sc))
    have h2 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg hhT
    push_cast at h1
    nlinarith [hMaxEqBy_2.hLogBound_13]
  have hpowImpl : (h * sc.T) ^ c' ≤ Real.exp Θ := by
    calc (h * sc.T) ^ c' = Real.exp (c' * Real.log (h * sc.T)) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 logInProof_166
  have hSqrtBound_2 : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hMaxEqBy_2.hLogBound_7
  have hTr : sc.T ^ (1 / 100 : ℝ) ≤ Real.exp Θ := by
    rw [Real.rpow_def_of_pos hT0Impl]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hTe : sc.T ≤ Real.exp Θ := by
    calc sc.T = Real.exp (Real.log sc.T) := (Real.exp_log hT0Impl).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hΘ
  have h8Impl : (8 : ℝ) ≤ Real.exp Θ := by linarith
  have hPowEqOneLeRpow_3 : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hr : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have hq1Impl : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have logInProof_150 : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (hq1Impl α)
  have hcTImpl : 0 ≤ ((c' + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_5
  have hLogEqLogNonneg_30 : Real.log Hn ≤ U := by
    have := hU α₀
    have := logInProof_150 α₀
    linarith
  have hUle : U ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by linarith
  have finsuppSingle_53 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 100 := by
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h3 : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1000 ≤ 5000))) hMaxEqBy_2.subfieldIdentity_2.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    have hTs : sc.T = (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    generalize sc.T ^ (1 / 1000 : ℝ) = s at h2 hTs hs0 ⊢
    rw [hTs]
    have h4 : s * 100 ≤ s ^ 1000 := by
      have h5 : (100 : ℝ) ≤ 2 ^ 999 := by
        calc (100 : ℝ) ≤ 2 ^ 7 := by norm_num
          _ ≤ 2 ^ 999 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      calc s * 100 ≤ s * 2 ^ 999 := by gcongr
        _ ≤ s * s ^ 999 := by gcongr
        _ = s ^ 1000 := by ring
    linarith
  obtain ⟨H, hPInProof_3⟩ : ∃ H : ℝ, H = Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := ⟨_, rfl⟩
  have hPowEqCastNonneg : (0 : ℝ) ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := Nat.cast_nonneg _
  have hfl : (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
  have expInProof_149 : 1 ≤ H := by rw [hPInProof_3]; linarith
  have realInProof_55 : H ≤ 2 * Hn * sc.T ^ (1 / 100 : ℝ) := by rw [hPInProof_3]; nlinarith
  have logInProof_157 : Real.log H ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 : Real.log H ≤ Real.log 2 + Real.log Hn + (1 / 100) * Real.log sc.T := by
      calc Real.log H ≤ Real.log (2 * Hn * sc.T ^ (1 / 100 : ℝ)) := Real.log_le_log (by linarith) realInProof_55
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_rpow hT0Impl]
    have h2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
    linarith
  obtain ⟨E, hBallIdentity_2⟩ : ∃ E : ℕ, E = ⌈H * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have hp1 : 1 ≤ (h * sc.T) ^ c' := one_le_pow₀ hhT
  have hB1 : 1 ≤ H * (h * sc.T) ^ c' := one_le_mul_of_one_le_of_one_le expInProof_149 hp1
  have hE1 : H * (h * sc.T) ^ c' ≤ E := by rw [hBallIdentity_2]; exact Nat.le_ceil _
  have hE2Impl : (E : ℝ) ≤ 2 * (H * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ H * (h * sc.T) ^ c')
    rw [hBallIdentity_2]
    linarith
  have hEle : (E : ℝ) ≤ 4 * Hn * (Real.exp Θ * Real.exp Θ) := by
    have h1 : H * (h * sc.T) ^ c' ≤ (2 * Hn * Real.exp Θ) * Real.exp Θ := by
      refine mul_le_mul (realInProof_55.trans ?_) hpowImpl (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hTr (by linarith)
    linarith
  obtain ⟨M, hMdefImpl⟩ : ∃ M : ℕ, M = ⌈Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have hExpEqOneLeExp : 1 ≤ Real.exp (max lo 0) := Real.one_le_exp (le_max_right _ _)
  have hPowEqOneLePow_60 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ hHahnSeriesIdentity
  have hB2 : 1 ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hExpEqOneLeExp hPowEqOneLePow_60) hp1
  have hM1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ M := by rw [hMdefImpl]; exact Nat.le_ceil _
  have hM2 : (M : ℝ) ≤ 2 * (Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c')
    rw [hMdefImpl]
    linarith
  have hMle : (M : ℝ) ≤ 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) := by
    have h1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤
        Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ :=
      mul_le_mul (mul_le_mul (Real.exp_le_exp.2 (max_le hlo (by linarith))) hSqrtBound_2 (by positivity)
        (by positivity)) hpowImpl (by positivity) (by positivity)
    linarith
  have hPowLeMax : (1 : ℝ) ≤ E := hB1.trans hE1
  have hExp_3 : 1 ≤ E := by exact_mod_cast hPowLeMax
  have hCardIdentity_50 : (1 : ℝ) ≤ M := hB2.trans hM1
  have hExp_6 : 1 ≤ M := by exact_mod_cast hCardIdentity_50
  obtain ⟨F, hArgIdentity⟩ : ∃ F : σ → ℕ, F = fun α => if e.LimitsPullbackCondition α then E else 1 := ⟨_, rfl⟩
  have hF1Impl : ∀ α, 1 ≤ F α := fun α => by rw [hArgIdentity]; dsimp only; split_ifs <;> omega
  have hFE : ∀ α, F α ≤ E := fun α => by rw [hArgIdentity]; dsimp only; split_ifs <;> omega
  have hExp_4 : ∀ π, F (e.up π) = E := fun π => by
    have hu : e.LimitsPullbackCondition (e.up π) := ⟨π, rfl⟩
    rw [hArgIdentity]; simp [hu]
  have hExp_5 : ∀ π, F (e.lo π) = 1 := fun π => by
    have hn : ¬ e.LimitsPullbackCondition (e.lo π) := by
      rintro ⟨π', h'⟩
      simp [InjectiveElimCondition.up, InjectiveElimCondition.lo] at h'
    rw [hArgIdentity]; simp [hn]
  have hExp_9 : ∀ α, (1 : ℝ) ≤ F α := fun α => by exact_mod_cast hF1Impl α
  have hExp_7 : ∀ α, (F α : ℝ) ≤ E := fun α => by exact_mod_cast hFE α
  obtain ⟨Q, hQEqAdd⟩ : ∃ Q : σ → ℕ, Q = fun α => q α * M * F α := ⟨_, rfl⟩
  have hQc : ∀ α, (Q α : ℝ) = q α * M * F α := fun α => by rw [hQEqAdd]; push_cast; ring
  have hNeZeroIdentity_4 : ∀ α, NeZero (Q α) := fun α => ⟨by
    rw [hQEqAdd]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne _) (by omega)) (by have := hF1Impl α; omega)⟩
  have logInProof_165 : ∀ α, (M : ℝ) ≤ Q α := fun α => by
    rw [hQc]
    calc (M : ℝ) = 1 * M * 1 := by ring
      _ ≤ q α * M * F α :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hq1Impl α) (Nat.cast_nonneg M)) (hExp_9 α) zero_le_one
          (by positivity)
  have hQPos : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [logInProof_165 α]
  have hExpEqCeilLtAddOne_2 : ∀ α, Real.log (Q α) ≤ Real.log (q α) + Real.log Hn + 8 * Θ := by
    intro α
    have hb : (Q α : ℝ) ≤ q α * Hn * Real.exp (8 * Θ) := by
      rw [hQc]
      have h1 : (M : ℝ) * F α ≤
          2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) :=
        mul_le_mul hMle ((hExp_7 α).trans hEle) (by positivity) (by positivity)
      have h2 : Real.exp (8 * Θ) =
          Real.exp Θ * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) := by
        simp only [← Real.exp_add]; ring_nf
      have h0 : 0 ≤ Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) :=
        mul_nonneg (by linarith) (by positivity)
      have h3 : 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) ≤
          Hn * Real.exp (8 * Θ) := by
        rw [h2]
        calc 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ))
            = 8 * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) := by ring
          _ ≤ Real.exp Θ * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) :=
            mul_le_mul_of_nonneg_right h8Impl h0
          _ = _ := by ring
      calc (q α : ℝ) * M * F α = q α * (M * F α) := by ring
        _ ≤ q α * (Hn * Real.exp (8 * Θ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by linarith [hq1Impl α])
        _ = _ := by ring
    have hq0Impl : (0 : ℝ) < q α := by linarith [hq1Impl α]
    have hHnNonneg : (0 : ℝ) < Hn := by linarith
    calc Real.log (Q α) ≤ Real.log (q α * Hn * Real.exp (8 * Θ)) := Real.log_le_log (hQPos α) hb
      _ = _ := by
        rw [Real.log_mul (mul_pos hq0Impl hHnNonneg).ne' (Real.exp_pos _).ne', Real.log_mul hq0Impl.ne' hHnNonneg.ne',
          Real.log_exp]
  have mvPowerSeriesPderiv_2 : ∀ α, Real.log (Q α) ≤ U := fun α => by linarith [hExpEqCeilLtAddOne_2 α, hU α]
  have hPosOfNeZeroIdentity : ∀ α, max lo 0 ≤ Real.log (Q α) := fun α => by
    calc max lo 0 = Real.log (Real.exp (max lo 0)) := (Real.log_exp _).symm
      _ ≤ Real.log (Q α) := by
        refine Real.log_le_log (Real.exp_pos _) ?_
        have h1 : Real.exp (max lo 0) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
          rw [mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hPowEqOneLePow_60 hp1)
        linarith [logInProof_165 α]
  have hByIdentity_829 : (50 : ℝ) ≤ Θ := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ sc.T :=
      le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000))) hMaxEqBy_2.subfieldIdentity_2.1
    have h2 : Real.log ((2 : ℝ) ^ (100 : ℕ)) ≤ Real.log sc.T := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    push_cast at h2
    linarith
  have hValueNonneg_21 : 0 < η := hMaxEqBy_2.hValuePos_2
  have hLe_62 : η ≤ 1 / 50 := by
    have h1 := hMaxEqBy_2.hLe_3
    have h2 : Θ ^ (-((c' + 1 : ℕ) : ℝ)) = (Θ ^ (c' + 1))⁻¹ := by
      rw [Real.rpow_neg hFrameIdentity_4, Real.rpow_natCast]
    have h3 : Θ ≤ Θ ^ (c' + 1) := by
      calc Θ = Θ ^ 1 := (pow_one Θ).symm
        _ ≤ Θ ^ (c' + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [h2] at h1
    calc η ≤ (Θ ^ (c' + 1))⁻¹ := h1
      _ ≤ Θ⁻¹ := inv_anti₀ (by linarith) h3
      _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) hByIdentity_829
  have hExpEqBy_8 : Real.exp ((k₁.toNat : ℕ) * η) ≤ 1.9 := by
    rcases le_or_gt 0 k₁ with hk | hk
    · have hc : ((k₁.toNat : ℕ) : ℝ) = (k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
      rw [hc]
      exact hH.ratio
    · have hc : k₁.toNat = 0 := Int.toNat_eq_zero.2 hk.le
      rw [hc]
      norm_num
  have expInProof_150 : ((k₁.toNat : ℕ) : ℝ) * η ≤ 1 := by
    have h1 := Real.add_one_le_exp (((k₁.toNat : ℕ) : ℝ) * η)
    linarith
  have hSubBound_2 : sc.T⁻¹ ≤ η := by
    calc sc.T⁻¹ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ ≤ η := hMaxEqBy_2.hPowBound_8
  have hOneLeMul_2 : ((k₁.toNat : ℕ) : ℝ) ≤ sc.T := by
    have h1 : ((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hSubBound_2 (Nat.cast_nonneg _)).trans expInProof_150
    calc ((k₁.toNat : ℕ) : ℝ) = (((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹) * sc.T := by field_simp
      _ ≤ 1 * sc.T := mul_le_mul_of_nonneg_right h1 hT0Impl.le
      _ = sc.T := one_mul _
  have hPowEqPowLePowRight_35 : sc.T ^ c' ≤ sc.T ^ (c' + 1) := pow_le_pow_right₀ coefficientNormInProof (Nat.le_succ c')
  have hPowEqPowLePowRight_194 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (c' + 1) := pow_le_pow_right₀ hhT (Nat.le_succ c')
  have hinv : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) hPowEqPowLePowRight_35
  subst hPInProof_3
  refine ⟨⟨h, η, k₁.toNat, listHeightLog, hValueNonneg_21, hLe_62⟩, Q, hNeZeroIdentity_4, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨hMaxEqBy_2.addLeLog.trans hinv, hMaxEqBy_2.hLe_13⟩, hOneLeMul_2, hExpEqBy_8.trans (by linarith), ?_, ?_, ?_, hMaxEqBy_2.realInProof_7, ?_,
      hMaxEqBy_2.powBoundInProof_17⟩
    · exact (pow_le_pow_right₀ coefficientNormInProof (Nat.le_succ c')).trans hMaxEqBy_2.maxBound
    · exact hPowEqPowLePowRight_194.trans hMaxEqBy_2.mulBoundInProof_2
    · exact hPowEqPowLePowRight_194.trans hMaxEqBy_2.hPowBound
    · intro P hP
      obtain ⟨p1, p2⟩ := hMaxEqBy_2.thin P hP
      refine ⟨p1, p2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · exact hPowEqPowLePowRight_194.trans hMaxEqBy_2.hPowBound_5
  ·
    have hLogLePow_13 : (sc.T ^ c' : ℝ) ≤ M := by
      have h1 : sc.T ^ c' ≤ (h * sc.T) ^ c' := pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hh1Impl) c'
      have h2 : (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hExpEqOneLeExp hPowEqOneLePow_60)
      linarith
    refine ⟨by norm_num, by norm_num; linarith, by simp, ?_, hH.natAbsLeSubgroup, fun α => (measurableConditionLeOne_5 (hH.ok α)).1,
      fun α => (measurableConditionLeOne_5 (hH.ok α)).2, fun α => ofApply_5 (hH.ok α) hH.hValueNonneg_14 _ rfl rfl rfl,
      fun α j μ hNeInProof => existsIcoToNat (hH.ok α) hH.hValueNonneg_14 _ rfl rfl hNeInProof,
      ofApplyMatrix_4 e hH.rBound_4 hH.powBoundInProof_5 hH.finsuppEqAdd, ?_, ?_, ?_, ?_, ?_, expInProof_149, logInProof_157, hMaxEqBy_2.hCardLePow.trans hr⟩
    · have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hTBound_2
      push_cast
      linarith
    · intro α
      have h1 : (m : ℝ) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) := by
        have h2 := hRangeFilterMembership α
        have h3 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
        push_cast at h2
        linarith
      calc ((5 : ℕ) : ℝ) ^ m * sc.T ^ c' = Real.exp (m * Real.log 5 + c' * Real.log sc.T) := by
            rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
              Real.exp_log (by positivity)]
            norm_num
        _ ≤ Real.exp (Real.log (q α)) := Real.exp_le_exp.2 h1
        _ = q α := Real.exp_log (by linarith [hq1Impl α])
    · intro α
      rw [hQc]
      calc (q α : ℝ) * sc.T ^ c' ≤ q α * M := mul_le_mul_of_nonneg_left hLogLePow_13 (by positivity)
        _ ≤ q α * M * F α := le_mul_of_one_le_right (by positivity) (hExp_9 α)
    · intro α
      have h1 : sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hExpEqOneLeExp
      dsimp only
      linarith [logInProof_165 α]
    · intro α
      linarith [mvPowerSeriesPderiv_2 α]
    · intro π
      dsimp only
      rw [hQc, hQc, hExp_4, hExp_5]
      have algebraMapInProof_162 : (q (e.lo π) : ℝ) ≤ q (e.up π) := by
        have h1 := hH.completionIdentity π
        have h2 : (1 : ℝ) ≤ Hn * J := one_le_mul_of_one_le_of_one_le hHn (by linarith [hH.powBoundInProof_9])
        have h3 := mul_le_mul_of_nonneg_right h2 (by linarith [hq1Impl (e.lo π)] : (0 : ℝ) ≤ q (e.lo π))
        linarith
      push_cast
      calc (Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c' * 1 * (q (e.lo π) * M * 1)
          = ((Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c') * (q (e.lo π) * M) := by ring
        _ ≤ E * (q (e.up π) * M) :=
          mul_le_mul hE1 (mul_le_mul_of_nonneg_right algebraMapInProof_162 (by positivity)) (by positivity) (by positivity)
        _ = q (e.up π) * M * E := by ring
  · exact fun α => ⟨(le_max_left _ _).trans (hPosOfNeZeroIdentity α), mvPowerSeriesPderiv_2 α, fun z hz => by linarith [hExpEqCeilLtAddOne_2 α, hz α]⟩
  · exact fun α => (hSup _ (hH.ok α)).1 (Q α) ((le_max_left _ _).trans (hPosOfNeZeroIdentity α)) (by linarith [mvPowerSeriesPderiv_2 α])

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition
