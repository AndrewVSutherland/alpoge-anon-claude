module

public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog
public import P.ResidueBoxFamilies.ProductApproximation.LogLeM
public import P.ResidueBoxFamilies.OrderReduction.SqrtMulIdentity
public import P.ResidueBoxFamilies.RationalPointProperty.SubmoduleLeAdd
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxProfiles.SqrtDistanceBounds.AddLeMatrix

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem sqrtLeAdd_6 {G M n δ δ₁ ce η e₀ L mulIdentity : ℝ} (hG0Impl : 0 ≤ G) (hGLeMul : G ≤ M * n) (hM : 1 ≤ M) (hn : 1 ≤ n)
    (hMulIdentityEqSqrt : mulIdentity = Real.sqrt n) (hδ : 0 ≤ δ) (hValueNonneg_65 : 0 ≤ δ₁) (hδ₁ : δ₁ ≤ 1) (hCeNonneg : 0 ≤ ce) (hce : ce ≤ η)
    (hη : η ≤ 1) (he0 : 0 ≤ e₀) (hL : 0 ≤ L) (hb : e₀ + L ≤ η) :
    ((Real.sqrt G + ((δ₁ + ce) * Real.sqrt M + e₀ + L)) ^ 2 - G + 20 * (δ + ce) * M * mulIdentity) / M ≤
      30 * n * (δ + δ₁ + η) := by
  subst hMulIdentityEqSqrt
  have hr : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
  have hp : 1 ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hM' : M = Real.sqrt M ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hn' : n = Real.sqrt n ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hG' : G = Real.sqrt G ^ 2 := (Real.sq_sqrt hG0Impl).symm
  have hg0 : 0 ≤ Real.sqrt G := Real.sqrt_nonneg _
  have hg : Real.sqrt G ≤ Real.sqrt M * Real.sqrt n := by
    rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt hGLeMul
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < M)]
  generalize Real.sqrt G = g at hg0 hg hG' ⊢
  generalize Real.sqrt M = r at hr hM' hg ⊢
  generalize Real.sqrt n = p at hp hn' hg ⊢
  subst hM' hn' hG'
  have hu0 : 0 ≤ δ₁ + ce := by linarith
  have hu2 : δ₁ + ce ≤ 2 := by linarith
  have hb0Impl : 0 ≤ e₀ + L := by linarith
  have hQ1Impl : 1 ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul hr hp zero_le_one (by linarith : (0 : ℝ) ≤ r)]
  have hpp : p ≤ p ^ 2 := by nlinarith
  have hrrImpl : r ≤ r ^ 2 := by nlinarith
  have hr2Impl : r ^ 2 ≤ r ^ 2 * p ^ 2 := by nlinarith
  have hrp : r * p ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul hrrImpl hpp (by linarith) (by nlinarith)]
  have hPowEqMulLeMulOfNonnegLeft_11 : r ^ 2 * p ≤ r ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_left hpp (by positivity)
  have h1 : g * ((δ₁ + ce) * r + e₀ + L) ≤ r * p * ((δ₁ + ce) * r + e₀ + L) :=
    mul_le_mul_of_nonneg_right hg (by positivity)
  have h2 : ((δ₁ + ce) * r + e₀ + L) ^ 2 ≤ 2 * ((δ₁ + ce) * r) ^ 2 + 2 * (e₀ + L) ^ 2 := by
    nlinarith [sq_nonneg ((δ₁ + ce) * r - (e₀ + L))]
  have h4 : ((δ₁ + ce) * r) ^ 2 ≤ 2 * (δ₁ + ce) * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ (δ₁ + ce) * r ^ 2)
    nlinarith
  have h5 : (e₀ + L) ^ 2 ≤ e₀ + L := by nlinarith
  have k1Impl : (δ₁ + ce) * (r ^ 2 * p) ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hPowEqMulLeMulOfNonnegLeft_11 hu0
  have k2Impl : (e₀ + L) * (r * p) ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hrp hb0Impl
  have k3 : (δ₁ + ce) * r ^ 2 ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hr2Impl hu0
  have k4 : (e₀ + L) * 1 ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hQ1Impl hb0Impl
  have k5 : (δ + ce) * (r ^ 2 * p) ≤ (δ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hPowEqMulLeMulOfNonnegLeft_11 (by linarith)
  have k6 : (r ^ 2 * p ^ 2) * (6 * (δ₁ + ce) + 4 * (e₀ + L) + 20 * δ + 20 * ce) ≤
      (r ^ 2 * p ^ 2) * (30 * (δ + δ₁ + η)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [h1, h2, h4, h5, k1Impl, k2Impl, k3, k4, k5, k6]

set_option maxHeartbeats 800000 in
theorem existsMatrixE (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → MatrixInProof} {m e e₃ e'' : ℕ} {U R D o δ δ₁ Λ e₀ : ℝ} (v : FamImpl w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ carrierInProof_13 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → (∀ α, (P α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) →
    RationalPointInProof v R D o → ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) v (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, NeZeroFamZModCellData w sc (2 ^ e₃) (ofApply h η P α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le zMod_2 v (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (δ₁ * Real.sqrt (Fintype.card σ))) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → distLeAdd v (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ →
    e₃ + sc.n ≤ e → e'' + sc.n ≤ e₃ → 5 * sc.n ≤ e'' →
    Nonempty (mvPolynomialInProof_2 w sc h η P (fun _ : σ => 2 ^ e'') (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ)))
      (Real.sqrt (30 * sc.n * (δ + δ₁ + η)))) := by
  obtain ⟨hScIdentity_24, C₁, hsup⟩ := uLeLog hH
  obtain ⟨hPowBound_159, C₂, -, -, transvectionInProof_6⟩ := logLeM_3 hH
  obtain ⟨subalgebraMatrixOfReal, hend⟩ := CutOutInWeightImpl.mulIdentityLePow_2
  obtain ⟨hArtinLSeriesLog, hfacts⟩ := powBoundInProof_55 (max subalgebraMatrixOfReal 8)
  refine ⟨max hScIdentity_24 (max hPowBound_159 hArtinLSeriesLog), max (max subalgebraMatrixOfReal 8) (max C₁ C₂), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hs1⟩ := hsup ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, hs2Impl⟩ := transvectionInProof_6 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, hEquivIdentity⟩ := hfacts ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 10), ?_⟩
  intro B x carrierInProof_13 Θ w sc h η σ _ _ _ P m e e₃ e'' U R D o δ δ₁ Λ e₀ v hx hS extInProof hU2Impl hR0Impl hRBound_2 hD0 isHomogeneousTotalDegree_4 hONonneg_2 hOLePow
    hmn hLogIdentity_85 hValueNonneg hδ1 hValueNonneg_65 hMulEqBy_4 hP logHeightLeNum hAlgebraMapIffValuation hupImpl hValueNonneg_23 heInProof_2 hValueNonneg_51 hPowBound_116 hmodImpl hExpIdentity_2 he'' hMulEqBy_100
  have hS1 : MetricSpaceCountablePolynomialDep ce c₁ C₁ B x carrierInProof_13 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have hS2 : MetricSpaceCountablePolynomialDep ce c₂ C₂ B x carrierInProof_13 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have frameInProof_2 : MetricSpaceCountablePolynomialDep ce c₃ (max subalgebraMatrixOfReal 8) B x carrierInProof_13 Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (le_max_left _ _) le_rfl
  obtain ⟨hByIdentity, hPowEqBy_5, hTT, hDisjointUnionIdentity, hLtOfMulLtMulLeft, -, hAddLeFoldl, hErrBound, hPowBound_3, intermediateFieldInProof_131⟩ := hEquivIdentity hx frameInProof_2
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLe_50 : (100 : ℝ) ≤ Θ := hS.step.ge
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hEInProof_7 : carrierInProof_13 ≤ Θ := hS.hLe_14
  have hValueNonneg_21 : 0 < η := hS.hValuePos_2
  have hOneBound_22 : η ≤ 1 / 10000 := hS.step.arithmeticPos
  have hLe_80 : Θ⁻¹ ≤ η := (inv_le_comm₀ hValueNonneg_21 hFrameIdentity_4).mp hS.step.eta
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hPowBound_104 : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have logInProof_166 : Real.log (h * sc.T) ≤ Θ := hS.step.hT
  have hLogBound_37 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hT0Impl hTT
  have hLogEqLogNonneg_5 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hC1Nonneg : (10 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ) := by
    exact_mod_cast (by simp : 10 ≤ max (max c₁ c₂) (max c₃ 10))
  have hLogEqBy_298 : 10 * Real.log sc.T ≤ sc.n := by
    linarith [hS.hLogBound_8, mul_le_mul_of_nonneg_right hC1Nonneg hLogEqLogNonneg_5,
      mul_le_mul_of_nonneg_left hLogBound_37 (by positivity : (0 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ))]
  have hLogBound_41 : 1 ≤ Real.log sc.Y := by
    have hY : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) hY
  have hNBound_8 : (sc.n : ℝ) ≤ Θ := by
    linarith [hS.step.oneLeMulOfOneLeOfOneLe, mul_le_mul_of_nonneg_left hLogBound_41 (by positivity : (0 : ℝ) ≤ sc.n)]
  have hLogIdentity_138 : Real.log sc.T ≤ Θ := by linarith
  set t : ℝ := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have ht0Impl : 0 < t := Real.rpow_pos_of_pos hT0Impl _
  have hrp : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 10 ^ 5) = t ^ k := by
    intro k; rw [ht, ← Real.rpow_natCast (sc.T ^ (1 / 10 ^ 5 : ℝ)) k, ← Real.rpow_mul hT0Impl.le]; congr 1; ring
  have hPowIdentity_42 : Θ ≤ t :=
    (le_self_pow₀ (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_right subalgebraMatrixOfReal 8)).ne').trans hPowBound_3
  have hLeTransIdentity_19 : 100 ≤ t := by linarith
  have ht1Impl : 1 ≤ t := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b := fun a b hab => pow_le_pow_right₀ ht1Impl hab
  have hA : sc.T ^ (1 / 1000 : ℝ) = t ^ 100 := by rw [← hrp]; norm_num
  have hExpBound_9 : sc.T ^ (1 / 2 : ℝ) = t ^ 50000 := by rw [← hrp]; norm_num
  have tendstoFilter_6 : sc.T = t ^ 100000 := by rw [← hrp]; norm_num
  have ht2Impl : 100 * t ≤ t ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hLeTransIdentity_19 ht0Impl.le
  have addBound_7 : 10000 * t ≤ t ^ 3 := by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right ht2Impl ht0Impl.le, mul_le_mul_of_nonneg_left hLeTransIdentity_19 ht0Impl.le]
  have hmarkedIff : 100 * t ^ 100 ≤ t ^ 101 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left hLeTransIdentity_19 (pow_nonneg ht0Impl.le 100)]
  have hHmonoIdentity_11 := hmono 101 100000 (by norm_num)
  have hInfinitePlace_4 := hmono 2 100 (by norm_num)
  have hHmonoIdentity_9 := hmono 3 100 (by norm_num)
  have hPowEqHmono_11 : t ≤ t ^ 100 := by simpa using hmono 1 100 (by norm_num)
  have htT : t ^ 100 ≤ sc.T := by rw [tendstoFilter_6]; exact hmono 100 100000 (by norm_num)
  have hPowEqLeTrans_73 : Θ ≤ sc.T := by linarith
  rw [hA] at extInProof hU2Impl
  have hPowEqBy_393 : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith [mul_le_mul_of_nonneg_left this.le (by positivity : (0 : ℝ) ≤ sc.n)]
  have hpow2 : ∀ a b : ℕ, a + sc.n ≤ b → (2 : ℝ) ^ a * sc.T ^ 4 ≤ (2 : ℝ) ^ b := fun a b hab =>
    calc (2 : ℝ) ^ a * sc.T ^ 4 ≤ 2 ^ a * 2 ^ sc.n := mul_le_mul_of_nonneg_left hPowEqBy_393 (by positivity)
      _ = 2 ^ (a + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
  have hMulLeJ : sc.e ≤ (sc.T ^ subalgebraMatrixOfReal)⁻¹ :=
    hPowEqBy_5.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (le_max_left _ _)))
  have hUT : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith
  have hSuppLogBound : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have hLeTransIdentity_33 : NumberFieldFinrankCondition_9 w sc h η m 0 (FilterExpCondition.logInProof_3 η) (3 * sc.n * Real.log sc.Y) (U + 30 * Real.log sc.T)
      (5 * sc.n * Real.log 2) := (hs1 (w := w) hx hS1 hmn hUT).1
  have cardInProof_130 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have hSqrtEqSqrtOne : 1 ≤ Real.sqrt sc.n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have hSqrtEqBy_16 : Real.sqrt sc.n ≤ sc.n := by
    linarith only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ sc.n),
      mul_le_mul_of_nonneg_left hSqrtEqSqrtOne (Real.sqrt_nonneg (sc.n : ℝ))]
  have hMulIdentityLePow : Real.sqrt sc.n ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have hByIdentity_143 : ∀ α, rangeIoi sc.n (ofApply h η P α) (ofApply h η P α) ≤ sc.n := fun α =>
    (hs2Impl (w := w) hx hS2 hmn hP α).trans (by exact_mod_cast hmn)
  have hSqrtIdentity_31 : ∀ α, rangeIoi sc.n (ofApply h η P α) (ofApply h η P α) ≤ Real.sqrt sc.n ^ 2 := fun α => by
    rw [Real.sq_sqrt (by positivity)]; exact hByIdentity_143 α
  have hLogLeU : ∀ α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    push_cast; rw [Real.log_pow]; linarith
  have hEIdentity_4 : ∀ α : σ, ((2 ^ e'' : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e₃ : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ he''
  have hLeTransIdentity_60 : ∀ α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ hExpIdentity_2
  have hzcImpl : ∀ α : σ, 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e'' : ℕ) : ℝ) := fun _ => by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hMulEqBy_100) (Real.log_nonneg (by norm_num))
  have hLogEqLogNonneg_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have existsDenCast : 12 * Θ ≤ (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 := by
    have := Nat.le_ceil (12 * Θ / Real.log 2); rwa [div_le_iff₀ hLogEqLogNonneg_6] at this
  have hku : (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ 12 * Θ + 1 := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 12 * Θ / Real.log 2)) hLogEqLogNonneg_6
    rw [add_mul, div_mul_cancel₀ _ hLogEqLogNonneg_6.ne'] at this
    linarith [Real.log_two_lt_d9]
  have hqQ : ∀ α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) := fun _ => by
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hQ : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ∧
      Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T := fun _ => by
    push_cast; rw [Real.log_pow]
    exact ⟨by linarith [hS.step.oneLeMulOfOneLeOfOneLe], by linarith⟩
  have hnorm : ∀ X, IsUniformLocal X → radius (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← submoduleIdentity_5 v X hX, hExpBound_9]
    have h1 := ArtinLSeries.RampProfiles.DiteEqRightIffIsRatTheory.submoduleLeAdd_2 hR0Impl hONonneg_2 logHeightLeNum
    have h2 : sc.T ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
    have h3 := hmono 2 50000 (by norm_num)
    linarith
  have hlpImpl : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) = (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; push_cast; rw [Real.log_pow]
  have hCardIdentity_103 : 0 ≤ (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by positivity
  have hCardIdentity_104 : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ :=
    mul_le_mul hPowBound_104 (hLogIdentity_85.trans hEInProof_7) (by positivity) hFrameIdentity_4.le
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ))) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
  have hs2Impl : s ^ 2 = 1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) := by
    rw [hsdef, Real.sq_sqrt (by rw [hlpImpl]; linarith)]
  have hs1 : 1 ≤ s := by
    rw [hsdef]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [hlpImpl]; linarith)
  have hSupportEqMemCoe : s ≤ 2 * Θ := by
    have hsq : s ^ 2 ≤ (2 * Θ) ^ 2 := by rw [hs2Impl, hlpImpl]; linarith [mul_le_mul_of_nonneg_left hLe_50 hFrameIdentity_4.le]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hs0, Real.sqrt_sq (by positivity)] at this
  have hsTImpl : s ≤ sc.T := by linarith
  have hSideEqMulNonneg_2 : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) ≤ s ^ 2 := by rw [hs2Impl]; linarith
  have hLogEqBy_313 : Real.log (s / sc.T⁻¹) ≤ 2 * Real.log sc.T := by
    rw [div_inv_eq_mul]
    calc Real.log (s * sc.T) ≤ Real.log (sc.T * sc.T) :=
          Real.log_le_log (mul_pos (by linarith) hT0Impl) (mul_le_mul_of_nonneg_right hsTImpl hT0Impl.le)
      _ = 2 * Real.log sc.T := by rw [Real.log_mul hT0Impl.ne' hT0Impl.ne']; ring
  have hLogEqBy_234 : 0 ≤ Real.log (s / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hs1 coefficientNormInProof)
  have hLogEqBy_41 : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ Θ ^ 3 := by
    have memComplSingletonIff : s * (1 + Real.log (s / sc.T⁻¹)) ≤ (2 * Θ) * (1 + 2 * Θ) :=
      mul_le_mul hSupportEqMemCoe (by linarith) (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hLe_50 (sq_nonneg Θ), mul_le_mul_of_nonneg_left hLe_50 hFrameIdentity_4.le]
  have hPowEqPowLePowLeft_32 : Θ ^ 3 ≤ sc.T := (pow_le_pow_left₀ hFrameIdentity_4.le hPowIdentity_42 3).trans (hHmonoIdentity_9.trans htT)
  have hX : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ sc.T := hLogEqBy_41.trans hPowEqPowLePowLeft_32
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) intermediateFieldInProof_131
  have hDS : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    have h5 : (100 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) hLeTransIdentity_19 5
    have h6Impl : 10 ^ 9 * t ≤ t ^ 6 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right h5 ht0Impl.le]
    have h7 := hmono 6 100 (by norm_num)
    have hPowEqMulLeMulOfNonnegLeft_21 : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by rw [sq]; linarith [mul_le_mul_of_nonneg_left coefficientNormInProof hT0Impl.le]
    rw [le_div_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hPowEqMulLeMulOfNonnegLeft_21 h0.le]
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hT0Impl
  have hTuImpl : sc.T * u = 1 := mul_inv_cancel₀ hT0Impl.ne'
  have hOneDivIdentity_2 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) hTBound_2
  have hAddSubgroupIdentity_4 : (Fintype.card σ : ℝ) ≤ sc.T := by linarith
  have hPowEqInvPow_4 : (sc.T ^ 4)⁻¹ = u ^ 4 := (inv_pow sc.T 4).symm
  have hPowEqOneMul_2 : sc.T * u ^ 4 = u ^ 3 := by rw [show sc.T * u ^ 4 = (sc.T * u) * u ^ 3 by ring, hTuImpl, one_mul]
  have hPowEqOneMul : sc.T * u ^ 3 = u ^ 2 := by rw [show sc.T * u ^ 3 = (sc.T * u) * u ^ 2 by ring, hTuImpl, one_mul]
  have inlInProof_57 : 0 < (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ := mul_pos (by linarith) (by positivity)
  have hτ : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ u ^ 3 := by
    rw [hPowEqInvPow_4, ← hPowEqOneMul_2]; exact mul_le_mul_of_nonneg_right hAddSubgroupIdentity_4 (by positivity)
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by linarith [pow_le_one₀ hu0.le (by linarith : u ≤ 1) (n := 3)]
  have hCardEqBy_20 : ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ^ (3 / 4 : ℝ) ≤ Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge inlInProof_57 hτ1 (by norm_num)
  have hSqrtEqBy_23 : Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ≤ u / 6 := by
    have : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ (u / 6) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hOneDivIdentity_2 (sq_nonneg u)]
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq (by positivity)] at this
  have hSLeMul : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by rw [hA]; linarith
  have hSMembership_3 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ * sc.T ^ (1 / 1000 : ℝ) ≤ u ^ 2 := by
    calc _ ≤ u ^ 3 * sc.T := mul_le_mul hτ hSLeMul (Real.rpow_pos_of_pos hT0Impl _).le (pow_nonneg hu0.le 3)
      _ = u ^ 2 := by rw [mul_comm]; exact hPowEqOneMul
  have hPowEqPowPos_2 : 4 * Θ ^ 4 ≤ sc.T := by
    have h4 := pow_le_pow_left₀ hFrameIdentity_4.le hPowIdentity_42 4
    have h5 := hmono 5 100 (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hLeTransIdentity_19 (pow_nonneg ht0Impl.le 4)]
  have hκ : toFunToLex ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ ^ 2)⁻¹ := by
    unfold toFunToLex
    rw [show (2 * Θ ^ 2)⁻¹ = Real.sqrt (((2 * Θ ^ 2)⁻¹) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have hsq : ((2 * Θ ^ 2)⁻¹) ^ 2 = (4 * Θ ^ 4)⁻¹ := by rw [inv_pow]; ring
    have hPowIdentity_10 : u ≤ (4 * Θ ^ 4)⁻¹ := inv_anti₀ (by positivity) hPowEqPowPos_2
    rw [hsq]
    linarith [mul_le_mul_of_nonneg_left hOneDivIdentity_2 hu0.le]
  have hL0Impl : 0 ≤ Λ * toFunToLex ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) :=
    mul_nonneg hValueNonneg_23 (by unfold toFunToLex; exact Real.sqrt_nonneg _)
  have hL : Λ * toFunToLex ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ)⁻¹ := by
    calc _ ≤ Θ * (2 * Θ ^ 2)⁻¹ :=
          mul_le_mul heInProof_2 hκ (by unfold toFunToLex; exact Real.sqrt_nonneg _) hFrameIdentity_4.le
      _ = (2 * Θ)⁻¹ := by field_simp <;> ring
  have hbEq_2 : e₀ ≤ (2 * Θ)⁻¹ := by
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) = (t ^ 50000)⁻¹ := by rw [Real.rpow_neg hT0Impl.le, hExpBound_9]
    have h2 : 2 * Θ ≤ t ^ 50000 := by linarith [hmono 2 50000 (by norm_num)]
    rw [h1] at hPowBound_116
    exact hPowBound_116.trans (inv_anti₀ (by positivity) h2)
  have hCardEqBy_46 : e₀ + Λ * toFunToLex ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ η := by
    have : (2 * Θ)⁻¹ + (2 * Θ)⁻¹ = Θ⁻¹ := by field_simp <;> ring
    linarith
  have hCeNonneg : 0 ≤ ResidueFamilyEstimates.artinLSeries_4 sc := by unfold ResidueFamilyEstimates.artinLSeries_4 ResidueFamilyEstimates.oneInProof; positivity
  have hce : ResidueFamilyEstimates.artinLSeries_4 sc ≤ η := by
    have pointsInProof_15 : ResidueFamilyEstimates.artinLSeries_4 sc ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
      unfold ResidueFamilyEstimates.artinLSeries_4 ResidueFamilyEstimates.oneInProof; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have : ResidueFamilyEstimates.oneInProof sc 9 ≤ Θ ^ (max subalgebraMatrixOfReal 8) * ResidueFamilyEstimates.oneInProof sc 9 :=
      le_mul_of_one_le_left (by unfold ResidueFamilyEstimates.oneInProof; positivity) (one_le_pow₀ (by linarith))
    linarith
  have hG0Impl : 0 ≤ ∑ α, rangeIoi sc.n (ofApply h η P α) (ofApply h η P α) :=
    Finset.sum_nonneg (fun α _ => valueNonneg_60 _ _ _)
  have hGLeMul : ∑ α, rangeIoi sc.n (ofApply h η P α) (ofApply h η P α) ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc _ ≤ ∑ _α : σ, (sc.n : ℝ) := Finset.sum_le_sum (fun α _ => hByIdentity_143 α)
      _ = _ := by simp
  obtain ⟨st, -, -⟩ := hend (q := fun _ : σ => 2 ^ e) (q₂ := fun _ : σ => 2 ^ e₃) (q'' := fun _ : σ => 2 ^ e'')
    (Q := fun _ : σ => 2 ^ ⌈12 * Θ / Real.log 2⌉₊) (S := sc.T ^ (1 / 1000 : ℝ)) (SubmoduleSystemMatrixCondition := h * sc.T ^ 2)
    (S₁ := sc.T) (realInProof_39 := sc.T⁻¹) (mulIdentity := Real.sqrt sc.n) (s := s) (δ' := δ₁) (Λ := Λ) (e₀ := e₀)
    v hByIdentity hMulLeJ hLeTransIdentity_33 hP cardInProof_130 hSqrtEqSqrtOne hMulIdentityLePow hSqrtIdentity_31 hSuppLogBound hLogLeU hEIdentity_4 hLeTransIdentity_60 hzcImpl hqQ hQ logHeightLeNum hAlgebraMapIffValuation hnorm hupImpl hmodImpl hAddLeFoldl
    hs1 hsTImpl hSideEqMulNonneg_2 hX hDS
  have hLogBound_40 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (mul_pos h0 hT0Impl).ne' hT0Impl.ne']
    linarith
  have hderivPowAt : 4 * sc.T ^ 7 ≤ h := by
    have h1 : sc.T ^ 8 ≤ sc.T ^ (max subalgebraMatrixOfReal 8) := pow_le_pow_right₀ coefficientNormInProof (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ sc.T) (pow_pos hT0Impl 7).le]
  have hSubmoduleIdentity_43 : D + 2 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_left hLogBound_40 (by positivity : (0 : ℝ) ≤ 2 * sc.T ^ 6)]
  have hSupportEqBy_7 : o + 5 * sc.T⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have h10Impl : (5 : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 10)
      rw [hA] at this; linarith
    have h9Impl : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * sc.T⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hT0Impl]; norm_num
    rw [h9Impl]
    linarith [mul_le_mul_of_nonneg_right h10Impl (inv_nonneg.2 hT0Impl.le)]
  have hSqrtCard_3 : Real.sqrt (sqrtMulIdentity sc (∑ α, rangeIoi sc.n (ofApply h η P α) (ofApply h η P α)) (Fintype.card σ)
      (Real.sqrt sc.n) δ δ₁ e₀ Λ (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card σ) ≤
        Real.sqrt (30 * sc.n * (δ + δ₁ + η)) := by
    apply Real.sqrt_le_sqrt
    unfold sqrtMulIdentity
    exact sqrtLeAdd_6 hG0Impl hGLeMul hσ1 hn1 rfl hValueNonneg hValueNonneg_65 hMulEqBy_4 hCeNonneg hce (by linarith) hValueNonneg_51 hL0Impl hCardEqBy_46
  obtain ⟨s', -⟩ := mvPolynomialInProof_2.mono hSubmoduleIdentity_43 hLogEqBy_41 hSupportEqBy_7 hSqrtCard_3 st
  exact ⟨s'⟩

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
