module
public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.HcellSqrtTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory

theorem matrixGtSub_2 (f : ℤ → ℕ) (k' m : ℕ) (k₀ k₁ : ℤ) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → k₀ ≤ k ∧ k < k₁) : (MatrixInProof.matrixInProof_42 fun k => f k - k').SubringLamCondition m k₀ k₁ := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hj => ?_⟩
  · simp only [MatrixInProof.matrixInProof_42]
    split_ifs <;> (simp; try omega)
  · simp only [MatrixInProof.matrixInProof_42]
    split_ifs <;> simp
  · have := hm k
    simp only [MatrixInProof.matrixInProof_42]
    split_ifs with h1
    · omega
    · rfl
  · apply hs k
    intro h0
    apply hj
    simp [MatrixInProof.matrixInProof_42, h0]

theorem logNonneg_83 {η : ℝ} (hη : 0 < η) {Λ : Type} {f : Λ → ℤ → ℕ} (hW : AddMonoidAlgebraCondition η f) (t : Λ)
    (k : ℤ) (hk : f t k ≠ 0) : 0 ≤ k ∧ k < logInProof_3 η := by
  obtain ⟨h0, h1⟩ := hW t k hk
  refine ⟨h0, ?_⟩
  have h2 : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    exact h1
  have h3 : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
    rw [le_div_iff₀ hη]
    exact h2
  have h4 : ((k + 1 : ℤ) : ℝ) ≤ ((⌈Real.log 1.8 / η⌉ : ℤ) : ℝ) := by
    push_cast
    exact h3.trans (Int.le_ceil _)
  have h5 := Int.cast_le.mp h4
  show k < ⌈Real.log 1.8 / η⌉
  omega

theorem notNonemptyIffEqEmptySumEmptyLe_2 (sc : UltrafilterTendstoAtTopRepData) : sc.lo ≤ sc.Y := by
  have hNeInProof : sc.ω.S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have h1 := sc.ω.expLeAdd
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := hNeInProof
  exact (sc.existsComputableEffectiveCase P hP).1.trans (sc.existsComputableEffectiveCase P hP).2

theorem logLeSqrt_11 {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  linarith

theorem logLePow_88 {x b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hx1 : 1 ≤ x) (hx2 : 2 + c ≤ x)
    (hx3 : 16 * (b + 2) ^ 2 ≤ x) : (x + 2 + c) * (b + 2) * Real.log x ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hl := logLeSqrt_11 hx0
  have hAlgebraMapNeZero : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hs : 4 * (b + 2) ≤ Real.sqrt x := by
    have h1 : (4 * (b + 2)) ^ 2 ≤ x := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  calc (x + 2 + c) * (b + 2) * Real.log x ≤ (2 * x) * (b + 2) * (2 * Real.sqrt x) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hl hAlgebraMapNeZero (by positivity)
    _ = x * (4 * (b + 2)) * Real.sqrt x := by ring
    _ ≤ x * Real.sqrt x * Real.sqrt x := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hs hx0.le
    _ = x ^ 2 := by rw [mul_assoc, hsq]; ring

theorem powLeLog_39 {x T : ℝ} (hx : 100 ≤ x) (hT : x ^ 6000 ≤ T) :
    x ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 2 ∧ Real.log 2 + 10 * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 2 ∧
      T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have hx0 : 0 < x := by linarith
  have hPowEqPolynomial : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hPowEqPolynomial.le _
  have hTuImpl : T = (T ^ (1 / 1000 : ℝ)) ^ 1000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hPowEqPolynomial.le]
    norm_num
  set u := T ^ (1 / 1000 : ℝ) with hu
  have hLogHeightEqBy : x ^ 6 ≤ u := by
    have h1 : (x ^ 6) ^ 1000 ≤ u ^ 1000 := by
      rw [← pow_mul, ← hTuImpl]
      exact hT
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have hx3 : (10 : ℝ) ^ 6 ≤ x ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hx 3
    norm_num at this ⊢
    linarith
  have hPowIdentity_356 : x ^ 6 = x ^ 3 * x ^ 3 := by ring
  have k1Impl : x ^ 3 ≤ u / 2 := by nlinarith
  have hPowIdentity_10 : 4 ≤ u := by nlinarith
  refine ⟨k1Impl, ?_, ?_⟩
  · have hvImpl : x ^ 3 ≤ Real.sqrt u := by
      have h0 : (x ^ 3) ^ 2 ≤ u := by nlinarith
      have h1 := Real.sqrt_le_sqrt h0
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hlu := logLeSqrt_11 (by linarith : (0 : ℝ) < u)
    have hLogBound_42 : Real.log T = 1000 * Real.log u := by
      conv_lhs => rw [hTuImpl]
      rw [Real.log_pow]
      norm_num
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0
    have hl2Impl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [hLogBound_42]
    nlinarith
  · have h1 : u ^ 2 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [← hTuImpl] at h1
    nlinarith

theorem logBound_638 : Real.log 5 ≤ 2 := by
  have hMulLeMulOfNonnegRightIdentity_5 : (5 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith
  calc Real.log 5 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) hMulLeMulOfNonnegRightIdentity_5
    _ = 2 := Real.log_exp 2

theorem measurableConditionOfApply_6 {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) (h η : ℝ) :
    MeasurableCondition m (P.of_applyInProof h η) := by
  obtain ⟨hA, h1, hz, -⟩ := hP
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold MatrixInProof.of_applyInProof
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    exact (Measurable.of_discrete (f := fun k : ℤ => P j (k - 1))).comp hc
  · unfold MatrixInProof.of_applyInProof
    split_ifs
    · exact h1 _ _
    · exact zero_le_one
  · unfold MatrixInProof.of_applyInProof
    split_ifs
    · exact hA _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold MatrixInProof.of_applyInProof
    split_ifs
    · exact hz _ _ hj
    · rfl

def ScIndepConditionCondition_3 : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS countableAlgebraicNumbers : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ countableAlgebraicNumbers → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : PairMemDomUpperData) (sc sc' : UltrafilterTendstoAtTopRepData) (h : ℝ) (k₀ : ℤ), IndepCondition countableAlgebraicNumbers B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → ResidueFamilyEstimates.TendstoNhdsCondition sc' →
      AddBoundThinThinData ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → LogCondition_9 w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ EsImpl cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → AddMonoidAlgebraCondition η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ EsImpl → (2 : ℝ) ^ EsImpl ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      matrixMatrix_3 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (artinLSeries_16 e₀ EsImpl) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      MvPolynomialMatrixCarrier_2 w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (artinLSeries_16 e₀ EsImpl) E ρ o ε →
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', MeasurableCondition n ((MatrixInProof.matrixInProof_42 fun k => g α.1 (k + k₀) - α.2.1).of_applyInProof h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.AtTopMeasureCondition sc' Q ((MatrixInProof.matrixInProof_42 fun k => g α.1 k - α.2.1).of_applyInProof (h * Real.exp (-(k₀ * η))) η))) ∧
      (∀ α : Fin N × Fin n × Fin M', r ≤ (α.2.1 : ℕ) →
        ∃ ζ : NeZeroFamZModCellData w sc' q ((MatrixInProof.matrixInProof_42 fun k => g α.1 k - α.2.1).of_applyInProof (h * Real.exp (-(k₀ * η))) η),
          ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)

theorem maxSc : ScIndepConditionCondition_3 := by
  refine ⟨6000, fun c₄ hc₄ A a₄ ce cS countableAlgebraicNumbers hce hBoundedDegreeIdentity_3 B => ?_⟩
  refine ⟨max (max 100 (2 + (cS : ℝ))) (16 * (max B 0 + 2) ^ 2), ?_⟩
  intro x hx η hη existsCongr n hn hnx w sc sc' h k₀ hSet hk₀ hSideHM hn' hT' hY' heImpl hByIdentity hSE hSup q _ hq1Impl hq2Impl
    r N M' g e₀ EsImpl cF E ρ o ε D R hr1 hr hN hM' he₀ hNM sizesInProof_7 hg differentiableOnEqExp hScInProof_30 hScInProof_32 hE0 hE1 kInProof algebraMapInProof_148 hONonneg_2 hPrimrecSuccIdentity hε0 hSubMemPow
    hD hR st
  have hLeTransIdentity_6 : (100 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxc : 2 + (cS : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxb : 16 * (max B 0 + 2) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hByIdentity_644 : 6000 ≤ countableAlgebraicNumbers := by
    have : c₄ ≤ c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have subgroupInProof_18 : x ^ 6000 ≤ sc.T := (pow_le_pow_right₀ hx1 hByIdentity_644).trans hSet.tEqLeSelfPowLe
  obtain ⟨k1Impl, k2Impl, k3⟩ := powLeLog_39 hLeTransIdentity_6 subgroupInProof_18
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have hq0Impl : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hTY : sc.T ≤ sc.Y := by
    have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hSet.hPowLeH
    have hhT : sc.T ≤ h * sc.T := le_mul_of_one_le_left hLtOfLtOfLeIdentity.le hh1Impl
    have hMulEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ h * sc.T := coefficientNormInProof.trans hhT
    calc sc.T ≤ h * sc.T := hhT
      _ ≤ (h * sc.T) ^ countableAlgebraicNumbers := le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)
      _ ≤ sc.lo := hSet.mulBoundInProof_2
      _ ≤ sc.Y := notNonemptyIffEqEmptySumEmptyLe_2 sc
  have hLogEqLogLeLog_20 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log hLtOfLtOfLeIdentity hTY
  have hLogEqLogNonneg_67 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLogEqBy_324 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hBLtP : 0 ≤ max B 0 := le_max_right _ _
  have hLogIdentity_345 : Real.log sc.Y ≤ max B 0 * Real.log x :=
    hSet.hLogBound_5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLogEqLogNonneg_67)
  have hLogEqLogNonneg_12 : 0 ≤ Real.log sc.Y := hLogEqLogNonneg_5.trans hLogEqLogLeLog_20
  have hSqrtIdentity_3 : (n : ℝ) ≤ x := by
    have h1 : x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact hnx.trans h1
  have hrx : (r : ℝ) ≤ x := (Nat.cast_le.mpr hr).trans hSqrtIdentity_3
  have hP := logLePow_88 hBLtP (Nat.cast_nonneg cS) hx1 hxc hxb
  have hcTImpl : (cS : ℝ) * Real.log sc.T ≤ cS * (max B 0 * Real.log x) :=
    mul_le_mul_of_nonneg_left (hLogEqLogLeLog_20.trans hLogIdentity_345) (Nat.cast_nonneg _)
  have hAlgebraMapIdentity_8 : 0 ≤ max B 0 * Real.log x := mul_nonneg hBLtP hLogEqLogNonneg_67
  have hEqOnSubscheme : ((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : ((n : ℝ) + 2) * Real.log sc.Y ≤ (x + 2) * (max B 0 * Real.log x) :=
      mul_le_mul (by linarith) hLogIdentity_345 hLogEqLogNonneg_12 (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + 2 * ((x + 2 + cS) * Real.log x) := by ring
    have h2 : 0 ≤ (x + 2 + cS) * Real.log x := mul_nonneg (by linarith) hLogEqLogNonneg_67
    linarith
  have h5 := logBound_638
  have isUnitNatDegreeEqZeroOfIsUnit : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : (r : ℝ) * Real.log 5 ≤ x * 2 :=
      mul_le_mul hrx h5 (Real.log_nonneg (by norm_num)) hx0.le
    have h2 : x * 2 * 1 ≤ x * 2 * Real.log x := mul_le_mul_of_nonneg_left hLogEqBy_324 (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + x * 2 * Real.log x +
          2 * ((2 + cS) * Real.log x) := by ring
    have h3 : 0 ≤ (x + 2) * (max B 0 * Real.log x) := mul_nonneg (by linarith) hAlgebraMapIdentity_8
    have h4 : 0 ≤ (2 + cS) * Real.log x := mul_nonneg (by linarith) hLogEqLogNonneg_67
    linarith
  have hrn : r ≤ sc'.n := hn' ▸ hr
  have hLogIdentity_327 := hSup r hrn (((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4)
    (by rw [hn', hY', hT']) (by rw [hT'])
  have epInProof_3 : ∀ α : Fin N × Fin n × Fin M',
      (MatrixInProof.matrixInProof_42 fun k => g α.1 k - α.2.1).SubringLamCondition r 0 (logInProof_3 η) := fun α =>
    matrixGtSub_2 (g α.1) α.2.1 r 0 (logInProof_3 η) (hg α.1) (logNonneg_83 hη sizesInProof_7 α.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT']
    linarith
  · intro α
    have hMatrixIdentity_126 : (MatrixInProof.matrixInProof_42 fun k => g α.1 (k + k₀) - α.2.1).SubringLamCondition n (-k₀) (logInProof_3 η - k₀) :=
      matrixGtSub_2 (fun k => g α.1 (k + k₀)) α.2.1 n (-k₀) (logInProof_3 η - k₀)
        (fun k => (hg α.1 _).trans hr) (fun k hk => by
          have := logNonneg_83 hη sizesInProof_7 α.1 (k + k₀) hk
          omega)
    exact measurableConditionOfApply_6 hMatrixIdentity_126 h η
  · intro α
    have hQ : NeZero (2 ^ EsImpl) := ⟨pow_ne_zero _ two_ne_zero⟩
    have hQc : ((2 ^ EsImpl : ℕ) : ℝ) = (2 : ℝ) ^ EsImpl := by push_cast; ring
    have hAevalGtElim : (0 : ℝ) < (2 : ℝ) ^ EsImpl := by positivity
    have hExpBound_10 : (0 : ℝ) < sc.T ^ 10 := by positivity
    have hlowImpl : Real.log q + 10 * Real.log sc.T ≤ Real.log ((2 ^ EsImpl : ℕ) : ℝ) := by
      rw [hQc]
      have h1 := Real.log_le_log (mul_pos hq0Impl hExpBound_10) hScInProof_30
      rw [Real.log_mul hq0Impl.ne' hExpBound_10.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have hupImpl : Real.log ((2 ^ EsImpl : ℕ) : ℝ) ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
      rw [hQc]
      have h1 := Real.log_le_log hAevalGtElim hScInProof_32
      rw [Real.log_mul (by positivity) hExpBound_10.ne', Real.log_mul (by norm_num) hq0Impl.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have hLogIdentity_311 : Real.log ((2 ^ EsImpl : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨2 ^ EsImpl, hQ, ?_, ?_, ?_⟩
    · rw [hT', hQc]
      exact hScInProof_30
    · rw [hT']
      exact hLogIdentity_311
    · refine (hLogIdentity_327 _ (epInProof_3 α)).1 (2 ^ EsImpl) ?_ ?_
      · linarith
      · exact hLogIdentity_311.trans k3
  · intro α _
    refine (hLogIdentity_327 _ (epInProof_3 α)).2 q ?_ ?_
    · rw [hT']
      exact isUnitNatDegreeEqZeroOfIsUnit.trans hq1Impl
    · linarith

end ArtinLSeries.RpowLeRpowOfExponentLeRpowOneTheory.HcellSqrtTheory
