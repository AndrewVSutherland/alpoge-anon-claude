module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix
public import P.ResidueBoxFamilies.RationalPointProperty.SubringIdentityIdentity
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.RationalPointProperty.FamZMod
public import P.ResidueBoxFamilies.RationalPointProperty.MinGt
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroLeLog
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.FamilyClosenessBounds.NeZeroCard
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.RampProfiles.LogLeArtinLSeries

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BaseBoxTheory.MinLeMinRightTsubLeTsubRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter ArtinLSeries.Base

theorem matrixGt_89 {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (rEqZero : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : MatrixInProof.SubringLamCondition (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, hzeroImpl, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [hzeroImpl j k hj, rEqZero], fun j k hNeInProof => hsupp j k ?_⟩
  intro h0
  apply hNeInProof
  simp only [h0, rEqZero]

theorem matrixEqOfApply_8 (P : MatrixInProof) (f : ℝ≥0 → ℝ≥0) (rEqZero : f 0 = 0) (h η : ℝ) :
    MatrixInProof.of_applyInProof (fun j k => f (P j k)) h η = fun j μ => f (P.of_applyInProof h η j μ) := by
  funext j μ
  unfold MatrixInProof.of_applyInProof
  split_ifs <;> simp [rEqZero]

theorem logLeS_6 {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have hLeTransIdentity_27 : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have differentiableOnEqExp : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hLeTransIdentity_27)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right hLeTransIdentity_27 ht
  linarith

theorem mulLeOne_27 {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem addBound_569 {sc : UltrafilterTendstoAtTopRepData} (coefficientNormInProof : 1 ≤ sc.T) (hS : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    10 * ResidueFamilyEstimates.oneInProof sc 4 + 11 * ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
  have hT0Impl : 0 < sc.T := by linarith
  have e4 : ResidueFamilyEstimates.oneInProof sc 4 = ResidueFamilyEstimates.oneInProof sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_neg hT0Impl.le, ← Real.rpow_add hT0Impl]
    norm_num
  have depCondition_6 : ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hE : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (242 / 19683 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hpos : 0 < sc.T ^ (242 / 19683 : ℝ) := Real.rpow_pos_of_pos hT0Impl _
  have hinv : 21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have h9Impl : 0 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_nonneg hT0Impl.le _
  have h21 : 21 * ResidueFamilyEstimates.oneInProof sc 4 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    rw [e4]
    calc 21 * (ResidueFamilyEstimates.oneInProof sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹)
        = ResidueFamilyEstimates.oneInProof sc 9 * (21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹) := by ring
      _ ≤ ResidueFamilyEstimates.oneInProof sc 9 * 1 := mul_le_mul_of_nonneg_left hinv h9Impl
      _ = ResidueFamilyEstimates.oneInProof sc 9 := mul_one _
  linarith

theorem subringIdentityLeOne_2 (r i j : ℕ) (k : ℤ) : subringIdentity r i j k ≤ 1 := by
  unfold subringIdentity
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem oneBound_386 (η : ℝ) (m i j : ℕ) (k : ℤ) : matrixInProof_128 η m i j k ≤ 1 := by
  unfold matrixInProof_128
  split_ifs
  · exact subringIdentityLeOne_2 _ _ _ _
  · exact zero_le_one

theorem nNRealCoeLeCoeLe_2 {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 / 5 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem oneBound_439 {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  have := z.2
  linarith

theorem logInProof_141 {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    (matrixInProof_230 η m i).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · simp only [matrixInProof_230, matrixInProof_128]
    split_ifs
    · unfold subringIdentity
      gcongr
    · exact le_rfl
  · simp only [matrixInProof_230]
    exact oneBound_439 (oneBound_386 η m i j k)
  · simp only [matrixInProof_230, matrixInProof_128]
    split_ifs
    · unfold subringIdentity
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have h1 : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by
        rw [le_div_iff₀ hm0]
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      simp [Real.toNNReal_eq_zero.2 (by linarith : (1 : ℝ) - ((i : ℝ) + j) / m ≤ 0)]
    · simp
  · have hb : ExpCondition_6 η k := by
      by_contra hk
      apply hNeInProof
      simp [matrixInProof_230, matrixInProof_128, hk]
    obtain ⟨h1, h2⟩ := hb
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 hk))
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hk' hη.le)
      linarith
    · have hl : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := (Real.le_log_iff_exp_le (by norm_num)).2 h2
      have hl2Impl : Real.log (8 / 5) < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      have hlt : (k : ℝ) + 1 < Real.log 1.8 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have : k + 1 < FilterExpCondition.logInProof_3 η := by
        unfold FilterExpCondition.logInProof_3
        exact Int.lt_ceil.2 (by push_cast; exact hlt)
      omega

theorem ofApplyLeOne_3 {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) : (matrixInProof_230 η m i).of_applyInProof h η j μ ≤ 1 := by
  unfold MatrixInProof.of_applyInProof
  split_ifs
  · exact oneBound_439 (oneBound_386 η m i j _)
  · exact zero_le_one

theorem ofApplyBound_2 {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) :
    (matrixInProof_230 η m i).of_applyInProof h η j μ ≤ 1 / 5 := by
  unfold MatrixInProof.of_applyInProof
  split_ifs
  · exact nNRealCoeLeCoeLe_2 (oneBound_386 η m i j _)
  · exact zero_le

theorem ofApplyIdentity_19 {η : ℝ} (h : ℝ) (m i : ℕ) :
    (matrixInProof_128 η m i).of_applyInProof h η = (5 : ℝ≥0) • (matrixInProof_230 η m i).of_applyInProof h η := by
  funext j μ
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold MatrixInProof.of_applyInProof
  split_ifs
  · simp only [matrixInProof_230]
    field_simp
  · simp

end ArtinLSeries.Base.BaseBoxTheory.MinLeMinRightTsubLeTsubRightTheory

namespace ArtinLSeries.Base.BaseBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.RampProfiles ArtinLSeries.Filter ArtinLSeries.Base

set_option maxHeartbeats 800000 in
open MinLeMinRightTsubLeTsubRightTheory in
theorem sLePow_7 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N],
    InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : FamImpl w (BoxShearEstimates.Box fun _ : matrixInProof_2 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      RationalPointInProof y R' D o → distLeAdd y S Λ e →
      AlgebraMapCondition_2 sc (fun α : matrixInProof_2 κ m => (matrixInProof_230 η m α.2).of_applyInProof h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc W ((matrixInProof_223 kl hMap m α.2).of_applyInProof h η), (∀ α, NeZeroSubmoduleZModData (ζ α)) →
        Le zMod_2 y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) e₁) →
      AlgebraMapCondition_2 sc (fun α : matrixInProof_2 κ m => (matrixInProof_128 η m α.2).of_applyInProof h η) (FamImpl.smul 5 (famZMod_2 (1 / 5) (fun _ : matrixInProof_2 κ m => W) y)) (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (5 * δ + oneInProof sc 9) := by
  obtain ⟨mvPolynomialBound, hC⟩ := ArtinLSeries.RampProfiles.PowLeNamesTheory.MinLeMinRightTsubLeTsubRightTheory.logLeArtinLSeries_2 hH
  refine ⟨mvPolynomialBound, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hC ce hce
  refine ⟨0, c₁ + 10000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ H W _ hWDvdN hIdxEqLeDef_2 y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ _ _ _ extInProof hU2Impl
    _ _ hAlgebraMapIffValuation _
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hL0Impl : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hΘ : (100 : ℝ) ≤ Θ := H.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hPowLeT : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) H.hPowBound_11
  have hPowEqInvAnti : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) hPowLeT (by positivity)
  have hValueNonneg_28 : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have hLogBound_40 := logLeS_6 hValueNonneg_28
  have hLogBound_37 : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow hT0Impl]; ring
  have hPowEqLeTrans : Θ ^ 3 ≤ Θ ^ 10 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have hPowEqLeTrans_24 : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ hOneStrictBound_2 (by norm_num))
  have hSBound_6 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right hPowEqLeTrans_24 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hByIdentity : ResidueFamilyEstimates.TendstoNhdsCondition sc := H.subfieldIdentity_2
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.realInProof_9
    have hκ : (κ : ℝ) ≤ Θ := H.realInProof_13
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hσ : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : Θ * (2 * Θ) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have hValuePos_26 : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hTBound_2
    have e : ((1 / 5 : ℝ≥0) : ℝ) = 1 / 5 := by push_cast; ring
    rw [e]; linarith
  have hη : 0 < η := H.hη
  have existsCongr : η ≤ 1 / 50 := H.existsCongr
  have hSubBound_2 : η⁻¹ ≤ sc.T - 1 := by linarith [H.hLe_37]
  have hmn : m ≤ sc.n := H.natAbsLeSubgroup
  have hm1 : 1 ≤ m := H.m_pos
  have forAllData_2 : ∀ α : matrixInProof_2 κ m, (matrixInProof_230 η m α.2).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η) := fun α => logInProof_141 hη hm1 _
  have hp : ∀ (α : matrixInProof_2 κ m) j μ, (matrixInProof_230 η m α.2).of_applyInProof h η j μ ≤ 1 := fun α j μ =>
    ofApplyLeOne_3 h m α.2 j μ
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hPolynomialGtAlgebraMap : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have hLeTransIdentity_40 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right hPolynomialGtAlgebraMap.le (one_le_pow₀ coefficientNormInProof)) hWDvdN
  have hq4 : (W : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (Nat.cast_nonneg _)) hWDvdN
  have hLogBound_38 : Real.log N ≤ Θ := H.expBound_3
  have hLogLeU : Real.log N + 30 * Real.log sc.T ≤ U := by linarith
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := by
    obtain ⟨PrImpl, primeInProof_32⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
    exact ((sc.existsComputableEffectiveCase PrImpl primeInProof_32).1).trans (sc.existsComputableEffectiveCase PrImpl primeInProof_32).2
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) H.isDedekindDomainNeIsIntegral.hPowLeH
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
  have hLogEqLeMulOfOneLeLeft : (h * sc.T) ^ c ≤ sc.Y := le_trans H.isDedekindDomainNeIsIntegral.mulBoundInProof_2 hLtOfMulLtMulLeft
  have hHahnSeriesIdentity : 1 ≤ sc.Y := le_trans (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe) hLogEqLeMulOfOneLeLeft
  have hY0Impl : 0 < sc.Y := by linarith
  have hLLeY : 0 ≤ Real.log sc.Y := Real.log_nonneg hHahnSeriesIdentity
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
  have hbig : ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q := by
    intro Q _ hQ
    have hAevalGtElim : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
    have hpos : 0 < sc.Y ^ sc.n * (h * sc.T) ^ c := by positivity
    rw [← Real.log_le_log_iff hpos hAevalGtElim, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hc' : Real.log ((h * sc.T) ^ c) ≤ Real.log sc.Y := Real.log_le_log (by positivity) hLogEqLeMulOfOneLeLeft
    nlinarith [mul_nonneg (sub_nonneg.2 hn1) hLLeY]
  have existsMemEqSupValuation : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (gg : ℕ → ℝ → ℝ≥0) (α : matrixInProof_2 κ m),
      (∀ j μ, gg j μ = f ((matrixInProof_230 η m α.2).of_applyInProof h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q → Real.log Q ≤ sc.T →
      Nonempty (w.AtTopMeasureCondition sc Q gg) := by
    intro f hf rEqZero hf1 gg α hg Q _ hQ logInProof_156
    have hgeImpl : gg = fun j μ => f ((matrixInProof_230 η m α.2).of_applyInProof h η j μ) :=
      funext fun j => funext fun μ => hg j μ
    subst hgeImpl
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (matrixInProof_230 η m α.2 j k))
      H.isDedekindDomainNeIsIntegral hη existsCongr hSubBound_2 hmn (matrixGt_89 (forAllData_2 α) f hf rEqZero hf1)).1 Q (hbig Q hQ) logInProof_156
    rwa [matrixEqOfApply_8 _ _ rEqZero] at key
  have hex : ∀ (Q : matrixInProof_2 κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) ((matrixInProof_230 η m α.2).of_applyInProof h η)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) (fun j μ => min ((matrixInProof_230 η m α.2).of_applyInProof h η j μ) (1 / 5))) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) (fun j μ => (matrixInProof_230 η m α.2).of_applyInProof h η j μ - 1 / 5)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (matrixInProof_230 η m α.2).of_applyInProof h η)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • ((matrixInProof_230 η m α.2).of_applyInProof h η +
          fun j μ => min ((matrixInProof_230 η m α.2).of_applyInProof h η j μ) (1 / 5)))) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • ((matrixInProof_230 η m α.2).of_applyInProof h η +
          fun j μ => (matrixInProof_230 η m α.2).of_applyInProof h η j μ - 1 / 5))) := by
    intro Q _ _ logInProof_156 α
    have hValueEqZero_29 := (logInProof_156 α).1
    have hLogIdentity_120 : Real.log (Q α) ≤ sc.T := by linarith [(logInProof_156 α).2]
    refine ⟨existsMemEqSupValuation (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) hValueEqZero_29 hLogIdentity_120,
      existsMemEqSupValuation (fun z => min z (1 / 5)) (fun _ _ hzzImpl => min_le_min_right _ hzzImpl) (min_eq_left (by positivity))
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) hValueEqZero_29 hLogIdentity_120,
      existsMemEqSupValuation (fun z => z - 1 / 5) (fun _ _ hzzImpl => tsub_le_tsub_right hzzImpl _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) hValueEqZero_29 hLogIdentity_120,
      existsMemEqSupValuation (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ hzzImpl => by dsimp only; gcongr) (mul_zero _)
        (fun z hz => mulLeOne_27 (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) hValueEqZero_29 hLogIdentity_120,
      existsMemEqSupValuation (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 5)))
        (fun _ _ hzzImpl => by dsimp only; gcongr) (by simp)
        (fun z hz => mulLeOne_27 ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) hValueEqZero_29 hLogIdentity_120,
      existsMemEqSupValuation (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 5)))
        (fun _ _ hzzImpl => by dsimp only; gcongr) (by simp)
        (fun z hz => mulLeOne_27 ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) hValueEqZero_29 hLogIdentity_120⟩
  have hcell : ∀ α : matrixInProof_2 κ m, ∃ ζ : NeZeroFamZModCellData w sc W
      (fun j μ => (matrixInProof_230 η m α.2).of_applyInProof h η j μ - 1 / 5), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro α
    have hε0 : 0 < ε := H.ε_pos
    have h5 : (5 : ℝ) ≤ 16 / ε := by
      rw [le_div_iff₀ hε0]; linarith [H.cardDepLe]
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => matrixInProof_230 η m α.2 j k - 1 / 5)
      H.isDedekindDomainNeIsIntegral hη existsCongr hSubBound_2 hmn (matrixGt_89 (forAllData_2 α) (fun z => z - 1 / 5) (fun _ _ hzzImpl => tsub_le_tsub_right hzzImpl _)
        (zero_tsub _) (fun z hz => tsub_le_self.trans hz))).2 W ?_ ?_
    · rwa [matrixEqOfApply_8 _ (fun z => z - 1 / 5) (zero_tsub _)] at key
    · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h5 m) (by positivity)) hIdxEqLeDef_2
    · have := Real.log_le_log hPolynomialGtAlgebraMap hLeTransIdentity_40
      linarith
  have key1Impl := ResidueFamilyEstimates.minGt_4 (p := fun α : matrixInProof_2 κ m => (matrixInProof_230 η m α.2).of_applyInProof h η)
    (θ := (1 / 5 : ℝ≥0)) (q' := fun _ : matrixInProof_2 κ m => W)
    hByIdentity hσ hU' hθ hValuePos_26 hp (fun _ => hq4) (fun _ => hLogLeU) y hex hcell hAlgebraMapIffValuation
  have hPowEqBy_258 : AlgebraMapCondition_2 sc (fun α : matrixInProof_2 κ m => (matrixInProof_230 η m α.2).of_applyInProof h η)
      (famZMod_2 (1 / 5) (fun _ : matrixInProof_2 κ m => W) y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (δ + oneInProof sc 4) := by
    convert key1Impl using 2 with α
    funext j μ
    exact (inf_of_le_left (ofApplyBound_2 h m _ _ _)).symm
  have hLogIdentity_95 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hex2 : ∀ (Q : matrixInProof_2 κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧
        Real.log (Q α) ≤ U - 10 * Real.log sc.T + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) ((matrixInProof_230 η m α.2).of_applyInProof h η)) := by
    intro Q _ _ logInProof_156 α
    exact existsMemEqSupValuation (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α)
      (logInProof_156 α).1 (by linarith [(logInProof_156 α).2])
  have key2Impl := ResidueFamilyEstimates.famGt_4 (q := fun _ : matrixInProof_2 κ m => N) (y := famZMod_2 (1 / 5) (fun _ : matrixInProof_2 κ m => W) y)
    (p := fun α : matrixInProof_2 κ m => (matrixInProof_230 η m α.2).of_applyInProof h η) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 10 * Real.log sc.T) (δ := δ + oneInProof sc 4) hByIdentity hσ hLogIdentity_95 5
  have hDistGtToNNReal_2 := key2Impl hex2
  have hEqOnSubscheme := hDistGtToNNReal_2 hPowEqBy_258
  have hfunImpl : (fun α : matrixInProof_2 κ m => (matrixInProof_128 η m α.2).of_applyInProof h η) =
      fun α => (5 : ℝ≥0) • (matrixInProof_230 η m α.2).of_applyInProof h η := by
    funext α
    exact ofApplyIdentity_19 h m α.2
  rw [hfunImpl]
  refine BoxShearEstimates.artinLSeriesAct le_rfl ?_ hEqOnSubscheme
  have hb := addBound_569 coefficientNormInProof (by linarith : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
  have h4 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 4 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg hT0Impl.le _
  have h1 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg hT0Impl.le _
  have e5 : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
  rw [e5]
  linarith

end ArtinLSeries.Base.BaseBoxTheory
