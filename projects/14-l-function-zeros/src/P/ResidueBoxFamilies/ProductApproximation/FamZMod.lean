module

public import P.ResidueBoxFamilies.ProductApproximation.LogLeM
public import P.ResidueBoxFamilies.ProductApproximation.SwapElim
public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.OrderReduction.RationalPointGtSqrt
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.ProductApproximation.FamProductSubmodules
public import P.GaloisReductionEstimates.EquivariantFamilies.FamIdentity2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.EnvRpowLeOneOfOneLeOfNonposTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

def zMod_111 (N : ℕ) {τ : Type} (q : τ → ℕ) :
    (∀ k : τ × Fin N, ZMod (q k.1)) ≃ (∀ p : Fin N × τ, ZMod (q p.2)) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def famZMod_9 (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)] (y : FamImpl w (Box q)) :
    FamImpl w (∀ k : τ × Fin N, ZMod (q k.1)) :=
  FamilyOperations.comapSubmodule (zMod_111 N q) (FamilyOperations.uniqueApplySymmApply (zMod_111 N q)) (famBox_9 N y)

theorem sqrtIdentity_3 (N M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Real.sqrt (∑ _i : Fin N, (a * Real.sqrt M) ^ 2) = a * Real.sqrt ((M * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (a ^ 2 * M) = a ^ 2 * ((M * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem powBoundInProof_1481 {Θ : ℝ} (hΘ : 100 ≤ Θ) : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 7 := by
  have h6Impl : (100 : ℝ) ^ 6 ≤ Θ ^ 6 := pow_le_pow_left₀ (by norm_num) hΘ 6
  have h := mul_le_mul_of_nonneg_right h6Impl (by linarith : (0 : ℝ) ≤ Θ)
  calc (10 : ℝ) ^ 9 * Θ ≤ 100 ^ 6 * Θ := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
    _ ≤ Θ ^ 6 * Θ := h
    _ = Θ ^ 7 := by ring

theorem sqrtBound_4 {n M Θ ε o L : ℝ} (hn0Impl : 0 ≤ n) (hM0Impl : 0 ≤ M) (hΘ : 100 ≤ Θ) (hn : n ≤ Θ) (hM : M ≤ Θ)
    (hε0 : 0 ≤ ε) (hSubMemPow : ε ≤ 1) (hONonneg_2 : 0 ≤ o) (hPrimrecSuccIdentity : o ≤ 1) (hL0Impl : 0 ≤ L) (hL : L ≤ Θ) :
    10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ Θ ^ 3 := by
  have hsn : Real.sqrt n ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hn
  have hOneLeSM : Real.sqrt M ≤ Real.sqrt Θ := Real.sqrt_le_sqrt hM
  have hMaxEqLeMaxRight_2 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have ha2Impl : Real.sqrt Θ * Real.sqrt Θ = Θ := Real.mul_self_sqrt (by linarith)
  have hSqrtEqBy_14 : 10 ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hν : (Real.sqrt n + ε + 1) * Real.sqrt M ≤ (Real.sqrt Θ + 2) * Real.sqrt Θ :=
    mul_le_mul (by linarith) hOneLeSM hMaxEqLeMaxRight_2 (by linarith)
  have h2aImpl : 2 * Real.sqrt Θ + 2 ≤ Θ := by
    have := mul_le_mul_of_nonneg_right hSqrtEqBy_14 (by linarith : (0 : ℝ) ≤ Real.sqrt Θ)
    linarith
  have hsum : (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 ≤ 2 * Θ := by
    have : (Real.sqrt Θ + 2) * Real.sqrt Θ = Θ + 2 * Real.sqrt Θ := by rw [add_mul, ha2Impl, mul_comm 2]
    linarith
  have h0 : 0 ≤ (Real.sqrt n + ε + 1) * Real.sqrt M + o + 1 := by positivity
  calc 10 * ((Real.sqrt n + ε + 1) * Real.sqrt M + o + 1) * L ≤ 10 * (2 * Θ) * Θ :=
        mul_le_mul (by linarith) hL hL0Impl (by linarith)
    _ = 20 * Θ * Θ := by ring
    _ ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        (by linarith)
    _ = Θ ^ 3 := by ring

theorem minpolyLeFinrank_2 {N D h T Θ : ℝ} (hD0 : 0 ≤ D) (listHeightLog : 0 ≤ h) (hT0Impl : 0 ≤ T) (cardInProof_125 : N ≤ T) (isHomogeneousTotalDegree_4 : D ≤ h * Θ)
    (h9Impl : (10 : ℝ) ^ 9 * Θ ≤ T) : N * D ≤ h * T ^ 2 / 10 ^ 9 := by
  rw [le_div_iff₀ (by norm_num)]
  calc N * D * 10 ^ 9 ≤ T * (h * Θ) * 10 ^ 9 :=
        mul_le_mul_of_nonneg_right (mul_le_mul cardInProof_125 isHomogeneousTotalDegree_4 hD0 hT0Impl) (by norm_num)
    _ = (T * h) * (10 ^ 9 * Θ) := by ring
    _ ≤ (T * h) * T := mul_le_mul_of_nonneg_left h9Impl (mul_nonneg hT0Impl listHeightLog)
    _ = h * T ^ 2 := by ring

theorem exceptionalLeLogHeight {h T Θ : ℝ} (coefficientNormInProof : 1 ≤ T) (hh : T ^ 10 ≤ h) (hhT : Real.log (h * T) ≤ Θ)
    (hLogBound_47 : Real.log T ≤ Θ) (h2 : 2 * Θ ≤ T) : T ^ 5 * Real.log (h * T ^ 2) ≤ h := by
  have hT0Impl : 0 < T := by linarith
  have listHeightLog : 0 < h := lt_of_lt_of_le (pow_pos hT0Impl _) hh
  have hLogBound_40 : Real.log (h * T ^ 2) ≤ T := by
    rw [show h * T ^ 2 = (h * T) * T by ring, Real.log_mul (by positivity) hT0Impl.ne']
    linarith
  have h6Impl : T ^ 6 ≤ T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  calc T ^ 5 * Real.log (h * T ^ 2) ≤ T ^ 5 * T := mul_le_mul_of_nonneg_left hLogBound_40 (by positivity)
    _ = T ^ 6 := by ring
    _ ≤ h := h6Impl.trans hh

theorem distLeSqrt_6 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] {P : τ → MatrixInProof}
    {q : τ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ) (s : mvPolynomialInProof_2 w sc h η P q D R o ε) (hε0 : 0 ≤ ε)
    (hValueNonneg_21 : 0 ≤ η) (J : ∀ α, w.AtTopMeasureCondition sc (q α) (ofApply h η P α))
    (sinInProof_4 : CondSuccCondition (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)
      (η * Real.sqrt (Fintype.card τ)))
    (X : MixedSampleSpace → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : IsUniformLocal X) :
    dist ((famZMod_9 N s.y).Y X) (w.spanUniv_7 N J fun k ω => X ω k) ≤
      (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by
  let V : MixedSampleSpace → Fin N → ∀ α, ZMod (q α) := fun o i α => X o (α, i)
  have hV : IsUniformLocal V :=
    comapGt (boxInProof_12 N (q := q)) _
      (comapGt (FamilyOperations.uniqueApplySymmApply (zMod_111 N q)) X hX)
  have h1 : dist ((FamImpl.productSubmodules fun _ : Fin N => s.y).Y V)
      ((FamImpl.productSubmodules fun _ : Fin N => FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (ε * Real.sqrt (Fintype.card τ)) ^ 2) :=
    CondSuccCondition.productSubmodules (fun _ : Fin N => s.isOpenMemTarget) V hV
  have h2 : dist ((FamImpl.productSubmodules fun _ : Fin N => FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y V)
      ((FamImpl.productSubmodules fun _ : Fin N => FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y V) ≤
        Real.sqrt (∑ _i : Fin N, (η * Real.sqrt (Fintype.card τ)) ^ 2) :=
    CondSuccCondition.productSubmodules (fun _ : Fin N => sinInProof_4) V hV
  have h3 := MeanFixTheory_2.famIdentity_4 N J X hX
  rw [sqrtIdentity_3 N _ hε0] at h1
  rw [sqrtIdentity_3 N _ hValueNonneg_21] at h2
  change dist ((FamImpl.productSubmodules fun _ : Fin N => s.y).Y V) _ ≤ _
  rw [← h3]
  have ht := dist_triangle ((FamImpl.productSubmodules fun _ : Fin N => s.y).Y V)
    ((FamImpl.productSubmodules fun _ : Fin N => FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y V)
    ((FamImpl.productSubmodules fun _ : Fin N => FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y V)
  rw [dist_comm ((FamImpl.productSubmodules fun _ : Fin N => FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y V)] at ht
  have e : (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) =
      ε * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) + η * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ) := by ring
  rw [e]
  exact ht.trans (add_le_add h1 h2)

set_option maxHeartbeats 800000 in
theorem mvPolynomialBound_14 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 C₀ : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}
    {h η : ℝ} {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] {P : τ → MatrixInProof} {m : ℕ} {q : τ → ℕ}
    [∀ α, NeZero (q α)] {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card τ) → m ≤ sc.n → (∀ α, (P α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) →
    (∀ α, Real.log (q α) ≤ Θ) → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
    0 ≤ ε → ε ≤ 1 → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ s : mvPolynomialInProof_2 w sc h η P q D R o ε,
      RationalPointInProof (famZMod_9 N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) ∧
      (∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (ofApply h η P α)) (X : MixedSampleSpace → ∀ k : τ × Fin N, ZMod (q k.1)), IsUniformLocal X →
        dist ((famZMod_9 N s.y).Y X) (w.spanUniv_7 N J fun k ω => X ω k) ≤
          (ε + η) * Real.sqrt ((Fintype.card τ * N : ℕ) : ℝ)) ∧
      ∀ S Λ em : ℝ, distLeAdd s.y S Λ em → distLeAdd (famZMod_9 N s.y) S (N * Λ) (N * em) := by
  obtain ⟨hScIdentity_24, C₁, addSubgroupLam, -, Hn⟩ := mvPolynomialNonneg_2 hH
  obtain ⟨hPowBound_159, C₂, subringMvPolynomial_2, -, hSqrt_42⟩ := ofApplyGtFam_2 hH
  obtain ⟨hArtinLSeriesLog, rangeInProof_4⟩ := powBoundInProof_55 10
  refine ⟨max hScIdentity_24 (max hPowBound_159 hArtinLSeriesLog), max (max C₁ C₂) 10, fun ce hce => ?_⟩
  obtain ⟨c₁, realInProof_146⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, hLeTransLeMaxLeft_5⟩ := hSqrt_42 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, hRangeLeTrans⟩ := rangeInProof_4 ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 7), ?_⟩
  intro B x carrierInProof_13 Θ w sc h η τ _ _ _ P m q _ D R o ε N hx hS hmn hP hPowEqInvAnti_3 hR0Impl hRBound_2 hD0 isHomogeneousTotalDegree_4 hONonneg_2 hOLePow hε0 hSubMemPow hSqrtEqBy cardInProof_125 s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have hc2Impl : c₂ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_left c₃ _).trans (le_max_right _ _)
  have hc4Impl : 7 ≤ max (max c₁ c₂) (max c₃ 7) := (le_max_right c₃ _).trans (le_max_right _ _)
  have hcomapImpl : C₁ ≤ max (max C₁ C₂) 10 := (le_max_left _ _).trans (le_max_left _ _)
  have submoduleMatrix_8 : C₂ ≤ max (max C₁ C₂) 10 := (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : 10 ≤ max (max C₁ C₂) 10 := le_max_right _ _
  have hSn := MetricSpaceCountablePolynomialDep.mono hx hc1 hcomapImpl le_rfl hS
  have hMvPolynomialIdentity_18 := MetricSpaceCountablePolynomialDep.mono hx hc2Impl submoduleMatrix_8 le_rfl hS
  have hSfLeMul := MetricSpaceCountablePolynomialDep.mono hx hc3 hC3 le_rfl hS
  obtain ⟨-, -, -, hEInProof_19, hLtOfMulLtMulLeft, env, hr, -, -, intermediateFieldInProof_131⟩ := hRangeLeTrans hx hSfLeMul
  have hLe_50 : (100 : ℝ) ≤ Θ := hS.step.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hEInProof_7 : carrierInProof_13 ≤ Θ := hS.hLe_14
  have hMBound_10 : (Fintype.card τ : ℝ) ≤ Θ := hS.step.names
  have hPowEqPowLePowRight_101 : Θ ^ 7 ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 hc4Impl).trans hS.step.pow_le
  have hPowEqLeSelfPow_72 : Θ ≤ Θ ^ 7 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
  have h9Impl : (10 : ℝ) ^ 9 * Θ ≤ sc.T := (powBoundInProof_1481 hLe_50).trans hPowEqPowLePowRight_101
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogEqBy_37 : 1 ≤ Real.log sc.T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hLBound_3 : Real.log sc.T ≤ Θ := env.logBound_22.trans hEInProof_7
  have hTY : sc.T ≤ sc.Y := by
    have hSwapIdentity : sc.T ≤ h * sc.T := by
      have h1 : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans intermediateFieldInProof_131
      nlinarith
    linarith
  have hLogBound_41 : 1 ≤ Real.log sc.Y := hLogEqBy_37.trans (Real.log_le_log hT0Impl hTY)
  have hNBound_8 : (sc.n : ℝ) ≤ Θ := by
    have h1 := mul_le_mul_of_nonneg_left hLogBound_41 (Nat.cast_nonneg sc.n : (0 : ℝ) ≤ sc.n)
    linarith [env.hLogBound_7]
  have listHeightLog : 0 < h := lt_of_lt_of_le (pow_pos hT0Impl _) intermediateFieldInProof_131
  have hRpowLeOneOfOneLeOfNonposIdentity_3 : o ≤ 1 := hOLePow.trans (Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num))
  have hPowEqRpowNonneg_4 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have hLogBound : (N : ℝ) ≤ sc.T := cardInProof_125.trans hPowEqRpowNonneg_4
  have hσ1 : (1 : ℝ) ≤ Fintype.card τ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card τ) := Real.one_le_sqrt.mpr hσ1
  refine ⟨?_, fun J X hX => distLeSqrt_6 N s hε0 hS.hValuePos_2.le J (hLeTransLeMaxLeft_5 hx hMvPolynomialIdentity_18 hmn hP hPowEqInvAnti_3 J s.ζ) X hX, ?_⟩
  ·
    have sqrtLog_7 := realInProof_146 (q := q) hx hSn hmn hP hPowEqInvAnti_3 hONonneg_2 hOLePow hε0 s
    have onePoint_30 : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o := by
      have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
        (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
      linarith
    have transcendentalZMod : N * D ≤ h * sc.T ^ 2 / 10 ^ 9 := minpolyLeFinrank_2 hD0 listHeightLog.le hT0Impl.le hLogBound isHomogeneousTotalDegree_4 h9Impl
    have commuteInProof_56 : R ^ 2 ≤ N := (pow_le_pow_left₀ hR0Impl hRBound_2 2).trans hSqrtEqBy
    have hRT : R ≤ sc.T := by linarith
    have toSInProof := rationalPointGtSqrt hr hRT hLogBound transcendentalZMod s.rat sqrtLog_7 commuteInProof_56 onePoint_30
    have hPowIdentity_96 := rationalPointComapSubmodule (FamilyOperations.uniqueApplySymmApply (zMod_111 N q))
      (rationalPointComapSubmodule (boxInProof_12 N (q := q)) toSInProof)
    refine rationalPoint hPowIdentity_96 ?_ ?_ le_rfl
    · have hkeyImpl := sqrtBound_4 (Nat.cast_nonneg sc.n) (Nat.cast_nonneg (Fintype.card τ)) hLe_50 hNBound_8 hMBound_10 hε0 hSubMemPow
        hONonneg_2 hRpowLeOneOfOneLeOfNonposIdentity_3 (by linarith) hLBound_3
      have inlInr : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
      have := mul_le_mul_of_nonneg_left hkeyImpl inlInr
      calc 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) *
            Real.log sc.T = Real.sqrt N *
            (10 * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card τ) + o + 1) * Real.log sc.T) := by ring
        _ ≤ Real.sqrt N * Θ ^ 3 := this
        _ = Θ ^ 3 * Real.sqrt N := by ring
    · have := exceptionalLeLogHeight coefficientNormInProof intermediateFieldInProof_131 (hS.hT.trans hEInProof_7) hLBound_3 (by linarith)
      linarith
  ·
    intro S Λ em hm
    exact comapSubmodule_4 _ (comapSubmodule_4 _ (ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3.famProductSubmodules (N := N) (F := fun _ => s.y) fun _ => hm))

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2.EnvRpowLeOneOfOneLeOfNonposTheory

end
