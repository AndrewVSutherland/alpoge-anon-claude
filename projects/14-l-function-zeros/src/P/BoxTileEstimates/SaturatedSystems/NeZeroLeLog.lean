module
public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.BoxTileEstimates.SaturatedSystems.IsSaturatedPolynomial
public import P.ResidueBoxFamilies.RampProfiles.ExistsNeZeroMeasurableCondition
public import P.GaloisPrimeEstimates.ScaleParameters.LogBound
public import P.ResidueConePoints.ProjectiveLinePoints.BinEntropyBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.LtIffAddOneLeMeasurableZeroTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl ArtinLSeries.FullImpl.ToListSingletonMeasurableFromNatTheory

theorem measurableCondition_76 (n : ℕ) : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem artinLSeriesFullGe (g : TendstoFinsetSumCondition) : g.LamCondition (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem unfoldSumCongr_3 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) : g.LamCondition (rangeIndicator_2 g f) := by
  refine ⟨fun m i₀ _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold rangeIndicator_2
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · by_cases hi : i = i₀
      · subst hi
        rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
        rfl
      · rw [Set.indicator_of_notMem (fun h => hi (ZeroFreeHalfPlane.BinEntropyEqNegMulLogAddNegMulLogTheory.iEqJ_2 g h hμ)),
          Set.indicator_of_notMem (fun h => hi (ZeroFreeHalfPlane.BinEntropyEqNegMulLogAddNegMulLogTheory.iEqJ_2 g h hμ'))]
    · rfl
  · unfold rangeIndicator_2
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · exact Set.indicator_of_notMem (hμ i (Finset.mem_range.1 hi)) _
    · rfl

theorem measurableCondition_55 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) {n : ℕ} (hfnImpl : ∀ i, f i ≤ n) (p : Prop) [Decidable p] :
    MeasurableCondition n (if p then (0 : ℕ → ℝ → ℝ≥0) else rangeIndicator_2 g f) ∧
      g.LamCondition (if p then (0 : ℕ → ℝ → ℝ≥0) else rangeIndicator_2 g f) ∧
      ∀ m μ, (if p then (0 : ℕ → ℝ → ℝ≥0) else rangeIndicator_2 g f) m μ ≤ 1 := by
  split_ifs
  · exact ⟨measurableCondition_76 n, artinLSeriesFullGe g, fun _ _ => by simp⟩
  · exact ⟨measurableConditionRangeIndicator_2 g hfnImpl, unfoldSumCongr_3 g f, oneBound_39 g f⟩

theorem mulBoundInProof_474 {a b c a' b' c' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a ≤ a') (h2 : b ≤ b')
    (h3 : c ≤ c') : a * b * c ≤ a' * b' * c' :=
  mul_le_mul (mul_le_mul h1 h2 hb (ha.trans h1)) h3 hc (mul_nonneg (ha.trans h1) (hb.trans h2))

theorem powPos_25 {x E : ℝ} {k : ℕ} (hx : 1 ≤ x) (hE : 2 ≤ E) (h : x ≤ E ^ k) :
    ∃ m : ℕ, 0 < m ∧ x ≤ m ∧ (m : ℝ) ≤ E ^ (k + 1) := by
  refine ⟨⌈x⌉₊, Nat.ceil_pos.mpr (by linarith), Nat.le_ceil x, ?_⟩
  have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x by linarith)
  have naturalInProof_42 : 0 ≤ E ^ k := pow_nonneg (by linarith) k
  calc (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith
    _ ≤ E * E ^ k := mul_le_mul hE h (by linarith) (by linarith)
    _ = E ^ (k + 1) := by ring

theorem logLeAdd_7 {m : ℕ} {Θ E : ℝ} {K : ℕ} (hE : E = Real.exp Θ) (hm : 0 < m) (h : (m : ℝ) ≤ E ^ K) :
    Real.log m ≤ K * Θ := by
  subst hE
  have := Real.log_le_log (by exact_mod_cast hm) h
  rwa [Real.log_pow, Real.log_exp] at this

theorem powBoundInProof_84 {r : ℕ} {Θ E : ℝ} (hr : (r : ℝ) ≤ Θ) (hE : E = Real.exp Θ) :
    (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := by
  subst hE
  have h2 : (r : ℝ) + 1 ≤ 2 ^ r := by
    have := Nat.lt_iff_add_one_le.mp (Nat.lt_two_pow_self (n := r))
    exact_mod_cast this
  have h6Impl : (6 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h8Impl : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [h3]
    norm_num at h8Impl
    linarith
  calc (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ 3 ^ r * 2 ^ r := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 6 ^ r := by rw [← mul_pow]; norm_num
    _ ≤ Real.exp 3 ^ r := pow_le_pow_left₀ (by norm_num) h6Impl r
    _ = Real.exp (r * 3) := (Real.exp_nat_mul 3 r).symm
    _ ≤ Real.exp (3 * Θ) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp Θ ^ 3 := by rw [← Real.exp_nat_mul]; norm_num

theorem neZeroLeLog_2 (hdropHyp : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∀ ce : ℕ, ∃ c K : ℕ, 1 ≤ K ∧
    ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), g.β⁻¹ ≤ sc.τ → SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
    ∃ (q' q Q' Q q₀ : ℕ) (_ : NeZero q') (_ : NeZero q) (_ : NeZero Q') (_ : NeZero Q) (_ : NeZero q₀),
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' ∧
      (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q ∧
      (q' : ℝ) * sc.T ^ 10 ≤ Q' ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * sc.T ≤ sc.τ * q₀ ∧
      Real.log q' ≤ K * Θ ∧ Real.log q ≤ K * Θ ∧ Real.log Q' ≤ K * Θ ∧ Real.log Q ≤ K * Θ ∧
      Real.log q₀ ≤ K * Θ ∧
      Nonempty (w.AtTopMeasureCondition sc q (rangeIndicator_2 g f)) ∧
      Nonempty (∀ α, w.AtTopMeasureCondition sc Q (rangeIndicator_4 g f r k α)) ∧
      Nonempty (∀ α, w.AtTopMeasureCondition sc Q (rangeIndicator_6 g f r (r - k) α)) ∧
      Nonempty (∀ α, w.AtTopMeasureCondition sc q₀ (isSaturatedPolynomial r k g f α)) := by
  intro ce
  obtain ⟨cF, hF⟩ := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.existsNeZeroMeasurableCondition hdropHyp ce
  refine ⟨cF + 31, cF + 30, by omega, ?_⟩
  intro w sc g hArithmeticActionMemSubmodule hW hG leMaxLeft_2 he Θ r k hr hk leMaxLeft realInProof_61 hΘ hPowLeT logInProof_151 logInProof_149 f hf
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have inlInProof_57 : 0 < sc.τ := sc.valuePos_2
  have hτi : 0 ≤ sc.τ⁻¹ := inv_nonneg.mpr inlInProof_57.le
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hW.2.2.1
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB0 : 0 < g.β * sc.T := by linarith
  obtain ⟨E, hBallIdentity_2⟩ : ∃ E : ℝ, E = Real.exp Θ := ⟨_, rfl⟩
  have hE : Θ + 1 ≤ E := by rw [hBallIdentity_2]; exact Real.add_one_le_exp Θ
  have hE2Impl : (2 : ℝ) ≤ E := by linarith
  have hE1 : (1 : ℝ) ≤ E := by linarith
  have hE0 : (0 : ℝ) ≤ E := by linarith
  have hMaxEqBy : ∀ a b : ℕ, a ≤ b → E ^ a ≤ E ^ b := fun a b h => pow_le_pow_right₀ hE1 h
  have naturalInProof_42 : ∀ a : ℕ, 1 ≤ E ^ a := fun a => one_le_pow₀ hE1
  have hBEImpl : g.β * sc.T ≤ E := by rw [hBallIdentity_2]; exact (Real.log_le_iff_le_exp hB0).mp logInProof_149
  have zeroRe : sc.T ≤ E := by nlinarith
  have hCardLeG_2 : sc.τ⁻¹ ≤ E := ((inv_le_comm₀ inlInProof_57 filterInProof_54).mpr hArithmeticActionMemSubmodule).trans (by nlinarith)
  have hYE : sc.Y ^ sc.n ≤ E := by
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · linarith
    · rw [hBallIdentity_2]
      refine (Real.log_le_iff_le_exp h).mp ?_
      rw [Real.log_pow]
      exact logInProof_151
  have hExpBound_10 : sc.T ^ 10 ≤ E ^ 10 := pow_le_pow_left₀ hT0Impl.le zeroRe 10
  have hPowEqPowNonneg_12 : 0 ≤ sc.T ^ 10 := pow_nonneg hT0Impl.le 10
  have hD : (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := powBoundInProof_84 realInProof_61 hBallIdentity_2
  have hDn : (0 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) := by positivity
  have hA : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E ^ (cF + 1) := by
    have h1 : (g.β * sc.T) ^ cF ≤ E ^ cF := pow_le_pow_left₀ hB0.le hBEImpl cF
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E * E ^ cF :=
          (mul_le_mul_of_nonneg_right hYE (pow_nonneg hB0.le cF)).trans (mul_le_mul_of_nonneg_left h1 hE0)
      _ = E ^ (cF + 1) := by ring
  have hx1 : max (10 * sc.Y ^ sc.n * sc.T / sc.τ) 1 ≤ E ^ 4 := by
    refine max_le ?_ (naturalInProof_42 4)
    rw [div_eq_mul_inv]
    have h1 : 10 * sc.Y ^ sc.n ≤ E * E := by
      nlinarith [mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ E by linarith) hE0]
    calc 10 * sc.Y ^ sc.n * sc.T * sc.τ⁻¹ ≤ (E * E) * sc.T * sc.τ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hT0Impl.le) hτi
      _ ≤ (E * E) * E * E := mulBoundInProof_474 (mul_nonneg hE0 hE0) hT0Impl.le hτi le_rfl zeroRe hCardLeG_2
      _ = E ^ 4 := by ring
  obtain ⟨q', hCastPosIdentity_2, hMvPolynomialHx, hHq_5⟩ := powPos_25 (le_max_right _ _) hE2Impl hx1
  have hCastNonnegIdentity_50 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have h1 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have h := le_trans (le_max_left _ _) hMvPolynomialHx
    rw [div_le_iff₀ inlInProof_57] at h
    linarith
  have hx2 : max (max ((q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤
      E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (hMaxEqBy _ _ (by omega)))) (naturalInProof_42 _)
    calc (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
      _ ≤ E ^ (4 + 1) * E ^ 3 * E ^ 10 := mulBoundInProof_474 hCastNonnegIdentity_50 hDn hPowEqPowNonneg_12 hHq_5 hD hExpBound_10
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := hMaxEqBy _ _ (by omega)
  obtain ⟨q, hq0Impl, evalDerivative_2, hCoeffEqPolynomial⟩ := powPos_25 (le_max_right _ _) hE2Impl hx2
  have h2 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) evalDerivative_2
  have hALeAdd : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) evalDerivative_2
  have hx3 : max ((q' : ℝ) * sc.T ^ 10) 1 ≤ E ^ 15 := by
    refine max_le ?_ (naturalInProof_42 _)
    calc (q' : ℝ) * sc.T ^ 10 ≤ E ^ (4 + 1) * E ^ 10 := mul_le_mul hHq_5 hExpBound_10 hPowEqPowNonneg_12 (pow_nonneg hE0 _)
      _ = E ^ 15 := by ring
  obtain ⟨Q', hPolynomialIdentity_5, hPowPosLeMaxRight_3, hPowPosLeMaxRight⟩ := powPos_25 (le_max_right _ _) hE2Impl hx3
  have hCastNonnegIdentity_35 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h3 : (q' : ℝ) * sc.T ^ 10 ≤ Q' := le_trans (le_max_left _ _) hPowPosLeMaxRight_3
  have hPowLeX_3 : max (max (max ((q : ℝ) * sc.T ^ 10) ((Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10))
      (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 29) := by
    refine max_le (max_le (max_le ?_ ?_) (hA.trans (hMaxEqBy _ _ (by omega)))) (naturalInProof_42 _)
    · calc (q : ℝ) * sc.T ^ 10 ≤ E ^ (cF + 18 + 1) * E ^ 10 :=
            mul_le_mul hCoeffEqPolynomial hExpBound_10 hPowEqPowNonneg_12 (pow_nonneg hE0 _)
        _ = E ^ (cF + 29) := by ring
    · calc (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = Q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
        _ ≤ E ^ (15 + 1) * E ^ 3 * E ^ 10 := mulBoundInProof_474 hCastNonnegIdentity_35 hDn hPowEqPowNonneg_12 hPowPosLeMaxRight hD hExpBound_10
        _ = E ^ 29 := by ring
        _ ≤ E ^ (cF + 29) := hMaxEqBy _ _ (by omega)
  obtain ⟨Q, hAevalGtElim, hQx, hMulEqMulComm⟩ := powPos_25 (le_max_right _ _) hE2Impl hPowLeX_3
  have h4 : (q : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have h5 : (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have aevalInProof_86 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQx
  have hSubalgebraEqLeTrans_2 : max (max ((Q' : ℝ) * sc.T / sc.τ) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (hMaxEqBy _ _ (by omega)))) (naturalInProof_42 _)
    rw [div_eq_mul_inv]
    calc (Q' : ℝ) * sc.T * sc.τ⁻¹ ≤ E ^ (15 + 1) * E * E := mulBoundInProof_474 hCastNonnegIdentity_35 hT0Impl.le hτi hPowPosLeMaxRight zeroRe hCardLeG_2
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := hMaxEqBy _ _ (by omega)
  obtain ⟨q₀, hBotDistinct, hSubalgebraEqBy_2, hPowPosLeMaxRight_2⟩ := powPos_25 (le_max_right _ _) hE2Impl hSubalgebraEqLeTrans_2
  have h6Impl : (Q' : ℝ) * sc.T ≤ sc.τ * q₀ := by
    have h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hSubalgebraEqBy_2
    rw [div_le_iff₀ inlInProof_57] at h
    linarith
  have hPowIdentity_802 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hSubalgebraEqBy_2
  have hl1Impl : Real.log q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    logLeAdd_7 hBallIdentity_2 hCastPosIdentity_2 (hHq_5.trans (hMaxEqBy _ _ (by omega)))
  have hl2Impl : Real.log q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    logLeAdd_7 hBallIdentity_2 hq0Impl (hCoeffEqPolynomial.trans (hMaxEqBy _ _ (by omega)))
  have realInProof_36 : Real.log Q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    logLeAdd_7 hBallIdentity_2 hPolynomialIdentity_5 (hPowPosLeMaxRight.trans (hMaxEqBy _ _ (by omega)))
  have hltInProof : Real.log Q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    logLeAdd_7 hBallIdentity_2 hAevalGtElim (hMulEqMulComm.trans (hMaxEqBy _ _ (by omega)))
  have hLBound : Real.log q₀ ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    logLeAdd_7 hBallIdentity_2 hBotDistinct (hPowPosLeMaxRight_2.trans (hMaxEqBy _ _ (by omega)))
  have hOneLeMul_2 : ((cF + 30 : ℕ) : ℝ) * Θ ≤ sc.T := by
    have hK : ((cF + 30 : ℕ) : ℝ) ≤ Θ ^ (cF + 30) := by
      have h2p : ((cF + 30 : ℕ) : ℝ) ≤ 2 ^ (cF + 30) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := cF + 30)).le
      exact h2p.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    calc ((cF + 30 : ℕ) : ℝ) * Θ ≤ Θ ^ (cF + 30) * Θ := mul_le_mul_of_nonneg_right hK (by linarith)
      _ = Θ ^ (cF + 31) := by ring
      _ ≤ sc.T := hPowLeT
  have hWcImpl : SubringOrderExponentTestData cF sc g sc.T := ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.coefficientNormOneLePow hW (by omega)
  have hCoeffMemSubring : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ hB1 (by omega)).trans hG
  have hJImpl : ∀ (b : ℕ → ℝ → ℝ≥0) (m : ℕ) [NeZero m], MeasurableCondition sc.n b → g.LamCondition b → (∀ j μ, b j μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ m → Real.log m ≤ ((cF + 30 : ℕ) : ℝ) * Θ →
      Nonempty (w.AtTopMeasureCondition sc m b) :=
    fun b m _ hb hdiscInProof_2 hle hm hl => hF w sc g hWcImpl hCoeffMemSubring he hArithmeticActionMemSubmodule b m hb hdiscInProof_2 hle hm (hl.trans hOneLeMul_2)
  haveI : NeZero q := ⟨hq0Impl.ne'⟩
  haveI : NeZero Q := ⟨hAevalGtElim.ne'⟩
  haveI : NeZero q₀ := ⟨hBotDistinct.ne'⟩
  refine ⟨q', q, Q', Q, q₀, ⟨hCastPosIdentity_2.ne'⟩, inferInstance, ⟨hPolynomialIdentity_5.ne'⟩, inferInstance, inferInstance,
    h1, h2, h3, h4, h5, h6Impl, hl1Impl, hl2Impl, realInProof_36, hltInProof, hLBound,
    hJImpl _ q (measurableConditionRangeIndicator_2 g hf) (unfoldSumCongr_3 g f) (oneBound_39 g f) hALeAdd hl2Impl, ?_, ?_, ?_⟩
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := measurableCondition_55 g f hf ((α.2 : ℕ) < k)
    exact hJImpl (rangeIndicator_4 g f r k α) Q hs ho hl aevalInProof_86 hltInProof
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := measurableCondition_55 g f hf (r - k < (α.2 : ℕ))
    exact hJImpl (rangeIndicator_6 g f r (r - k) α) Q hs ho hl aevalInProof_86 hltInProof
  · exact ⟨fun α => Classical.choice (hJImpl (isSaturatedPolynomial r k g f α) q₀ (measurableCondition_37 k g hf α)
      (unfoldIsSaturated r k g f α) (oneBound_115 hr hk g f α) hPowIdentity_802 hLBound)⟩

end ArtinLSeries.FullImpl.LtIffAddOneLeMeasurableZeroTheory
