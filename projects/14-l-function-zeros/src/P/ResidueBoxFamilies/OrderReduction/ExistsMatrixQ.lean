module

public import P.ResidueBoxFamilies.OrderReduction.SqrtMulIdentity
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroLeLog
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsNeZeroLog2
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem existsMatrixQ : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {K P' P : σ → MatrixInProof} {q q₂ q₃ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ SubmoduleSystemMatrixCondition S₁ realInProof_39 mulIdentity s : ℝ} (θ : ℝ≥0) (u : FamImpl w (∀ α, ZMod (q α))),
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).SubringLamCondition m k₀ k₁) → (∀ α, (P' α).SubringLamCondition m k₀ k₁) → (∀ α, (P α).SubringLamCondition m k₀ k₁) → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ mulIdentity → mulIdentity ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, rangeIoi sc.n (ofApply h η P α) (ofApply h η P α) ≤ mulIdentity ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 40 * Real.log sc.T ≤ U) →
    zc ≤ lo → lo + ((c : ℝ) + 60) * Real.log sc.T ≤ U →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, q₃ α ∣ q₂ α) → (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₂ α) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 20 * Real.log sc.T) →
    RationalPointInProof u R D o → ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η K) u lo U δ →
    (∀ X : MixedSampleSpace → ∀ α, ZMod (q α), IsUniformLocal X → radius ((univCard θ u).Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, NeZeroFamZModCellData w sc (q₂ α) (ofApply h η P' α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le zMod_2 u (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (δ' * Real.sqrt (Fintype.card σ))) →
    distLeAdd u S Λ e₀ →
    ElimBoundHRData SubmoduleSystemMatrixCondition S₁ realInProof_39 → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * (θ + 1) * s * (1 + Real.log (s / realInProof_39)) + 3 ≤ S₁ → D + S₁ ^ 6 * Real.log SubmoduleSystemMatrixCondition ≤ SubmoduleSystemMatrixCondition / 10 ^ 9 →
    ∃ st : mvPolynomialInProof_2 w sc h η P q'' (D + 3 * S₁ ^ 6 * Real.log SubmoduleSystemMatrixCondition) (R + 20 * (θ + 1) * s * (1 + Real.log (s / realInProof_39)) + 3)
        (o + (2 * θ + 8) * realInProof_39)
        (Real.sqrt (sqrtMulIdentity sc (∑ α, rangeIoi sc.n (ofApply h η P α) (ofApply h η P α)) (Fintype.card σ) mulIdentity
          (δ + 3 * ResidueFamilyEstimates.oneInProof sc 4) (δ' + 4 * ResidueFamilyEstimates.oneInProof sc 4) e₀ Λ S / Fintype.card σ)),
      st.y = restrictImpl 1 q'' (univCard θ u) ∧
        ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * ResidueFamilyEstimates.oneInProof sc 4) := by
  obtain ⟨cbImpl, hcb⟩ := mulIdentityLePow_2
  obtain ⟨cc, hcc⟩ := ResidueFamilyEstimates.existsNeZeroLog_4
  obtain ⟨caImpl, hca⟩ := ResidueFamilyEstimates.neZeroLeLog_4
  refine ⟨max (max cbImpl cc) caImpl, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ K P' P q q₂ q₃ q'' Q _ _ _ _ _ R D o δ δ' S Λ e₀ SubmoduleSystemMatrixCondition S₁ realInProof_39 mulIdentity s θ u
    hT he hsup hForAllDataIdentity sumPiEquivProdPiInProof_2 hMatrixIdentity_10 hθ hKP hHP_8 hσ hSqrtEqOneLeSqrt hMulIdentityEqSqrt transvectionInProof_6 hU hq hLogBound_56 hLogEqBy_15 qInProof_8 qInProof_12 qInProof_2 hScHn qInProof_9 qInProof_10
    hqQ hQ logHeightLeNum hAlgebraMapIffValuation sqrtLog_7 hle hmodImpl hAddLeFoldl hs1 hsS logInProof_150 hRS hDS
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hMaxIdentity : ∀ n : ℕ, (1 : ℝ) ≤ sc.T ^ n := fun n => one_le_pow₀ coefficientNormInProof
  have hPowEqPowLePowRight_66 : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun hab => pow_le_pow_right₀ coefficientNormInProof hab
  have hcast : ∀ {x y : ℝ} (n : ℕ), 0 ≤ x → x * sc.T ^ n ≤ y → x ≤ y :=
    fun n hx hxy => le_trans (le_mul_of_one_le_right hx (hMaxIdentity n)) hxy
  have hpos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hHcastIdentity_2 : ∀ α, (q₃ α : ℝ) ≤ q₂ α := fun α => hcast _ (Nat.cast_nonneg _) (hScHn α)
  have hLogIdentity_36 : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have h1 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (qInProof_12 α)
    have h2 := Real.log_le_log (hpos (q₂ α)) h1
    linarith [hq α]
  have hLogIdentity_202 : ∀ α, Real.log (q₃ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos (q₃ α)) (hHcastIdentity_2 α)).trans (hLogIdentity_36 α)
  have hLogIdentity_382 : ∀ α, zc ≤ Real.log (q₂ α) := fun α =>
    (qInProof_9 α).trans (Real.log_le_log (hpos (q₃ α)) (hHcastIdentity_2 α))
  have hLogIdentity_369 : ∀ α, Real.log (Q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [(hQ α).2]
  have hLogLePow_12 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hLogIdentity_369 α).trans hU
  have hPowIdentity_674 : ∀ α, (q₂ α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (hcast 4 (Nat.cast_nonneg _) (qInProof_12 α)) (pow_nonneg hT0Impl.le _)) (hqQ α)
  have hPowIdentity_780 : ∀ α, (q₃ α : ℝ) * sc.T ^ cc ≤ q₂ α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (hPowEqPowLePowRight_66 ((le_max_right cbImpl cc).trans (le_max_left _ _))) (Nat.cast_nonneg _)) (hScHn α)
  have hMatrixEqBy_58 : ∀ X : σ → MatrixInProof, (∀ α, (X α).SubringLamCondition m k₀ k₁) → ∀ α, (matrixInProof_131 θ X α).SubringLamCondition m k₀ k₁ := by
    intro X hX α
    have hok := hX α
    simp only [MatrixInProof.SubringLamCondition] at hok ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hok
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      simp only [matrixInProof_131]
      exact min_le_min_right _ (h1 k hij)
    · intro j k
      simp only [matrixInProof_131]
      exact (min_le_left _ _).trans (h2 j k)
    · intro j k hj
      simp only [matrixInProof_131, h3 j k hj]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
    · intro j k hNeInProof
      apply h4 j k
      intro h0
      apply hNeInProof
      simp only [matrixInProof_131, h0]
      exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  have hMatrixIdentity_78 := hMatrixEqBy_58 P' sumPiEquivProdPiInProof_2
  have hOfApplyIdentity_18 : ∀ α, (fun j μ => ofApply h η K α j μ - θ) = ofApply h η P α := by
    intro α; funext j μ
    simp only [ofApply, MatrixInProof.of_applyInProof]
    split_ifs
    · exact hKP α j _
    · exact zero_tsub θ
  have hOfApplyIdentity_13 : ∀ α, (fun j μ => ofApply h η P' α j μ - θ) = ofApply h η P α := by
    intro α; funext j μ
    simp only [ofApply, MatrixInProof.of_applyInProof]
    split_ifs
    · exact hHP_8 α j _
    · exact zero_tsub θ
  have hMatrixEqMin : ∀ (X : σ → MatrixInProof) α, ofApply h η (matrixInProof_131 θ X) α = fun j μ => min (ofApply h η X α j μ) θ := by
    intro X α; funext j μ
    simp only [ofApply, MatrixInProof.of_applyInProof, matrixInProof_131]
    split_ifs
    · rfl
    · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm
  have hOfApplyEqMin := hMatrixEqMin P'
  have hOfApplyIdentity_23 : ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (ofApply h η P' α)) := fun α =>
    (hsup _ (sumPiEquivProdPiInProof_2 α)).1 (Q α) (hQ α).1 (hLogIdentity_369 α)
  have hMinIdentity_10 : ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (fun j μ => min (ofApply h η P' α j μ) θ)) := fun α => by
    rw [← hOfApplyEqMin α]; exact (hsup _ (hMatrixIdentity_78 α)).1 (Q α) (hQ α).1 (hLogIdentity_369 α)
  have hOfApplyIdentity_21 : ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (fun j μ => ofApply h η P' α j μ - θ)) := fun α => by
    rw [hOfApplyIdentity_13 α]; exact (hsup _ (hMatrixIdentity_10 α)).1 (Q α) (hQ α).1 (hLogIdentity_369 α)
  have hLogBound_114 : ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : NeZeroFamZModCellData w sc n (fun j μ => min (ofApply h η P' α j μ) θ), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro α n _ h1 h2
    rw [← hOfApplyEqMin α]
    exact (hsup _ (hMatrixIdentity_78 α)).2 n h1 h2
  have hex' : ∀ α, ∃ ζ : NeZeroFamZModCellData w sc (q₂ α) (ofApply h η P' α), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := fun α =>
    (hsup _ (sumPiEquivProdPiInProof_2 α)).2 (q₂ α) (hLogIdentity_382 α) (hLogIdentity_36 α)
  choose ζ' hζ' using hex'
  have hCeNonneg : 0 < ResidueFamilyEstimates.oneInProof sc 4 := by
    unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_pos_of_pos hT0Impl _
  have hNNRealEqBy : Real.sqrt (∑ _α : σ, ResidueFamilyEstimates.oneInProof sc 4 ^ 2) = ResidueFamilyEstimates.oneInProof sc 4 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq hCeNonneg.le, mul_comm]
  have hT2Impl : (2 : ℝ) ≤ sc.T :=
    le_trans (by norm_num) (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT.1)
  have hMatrix_21 : ∀ X : σ → MatrixInProof, (∀ α, (X α).SubringLamCondition m k₀ k₁) →
      ∀ α, MatrixInProof.SubringLamCondition (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) m k₀ k₁ := by
    intro X hX α
    have hok := hX α
    simp only [MatrixInProof.SubringLamCondition] at hok ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hok
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k i j hij
      exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
    · intro j k
      have hp := h2 j k
      have hm : min (X α j k) θ ≤ 1 := (min_le_left _ _).trans hp
      calc (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
        _ = 1 := by norm_num
    · intro j k hj
      simp [h3 j k hj, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
    · intro j k hNeInProof
      apply h4 j k
      intro h0
      apply hNeInProof
      simp [h0, min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have hMatrixIdentity_212 : ∀ (X : σ → MatrixInProof) α, MatrixInProof.of_applyInProof (fun j k => (1 / 2 : ℝ≥0) * (X α j k + min (X α j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (ofApply h η X α + fun j μ => min (ofApply h η X α j μ) θ) := by
    intro X α; funext j μ
    simp only [MatrixInProof.of_applyInProof, ofApply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    split_ifs
    · rfl
    · simp [min_eq_left (zero_le : (0 : ℝ≥0) ≤ θ)]
  have hMatrixIdentity_85 := hMatrix_21 P' sumPiEquivProdPiInProof_2
  have hCardBoundEqBy_2 := hMatrixIdentity_212 P'
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q' α) (ofApply h η K α)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q' α) (fun m μ => min (ofApply h η K α m μ) θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q' α) (fun m μ => ofApply h η K α m μ - θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q' α)
          ((1 / 2 : ℝ≥0) • (ofApply h η K α + fun m μ => min (ofApply h η K α m μ) θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hsup _ (hForAllDataIdentity α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_⟩
    · rw [← hMatrixEqMin K α]; exact (hsup _ (hMatrixEqBy_58 K hForAllDataIdentity α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [hOfApplyIdentity_18 α]; exact (hsup _ (hMatrixIdentity_10 α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← hMatrixIdentity_212 K α]; exact (hsup _ (hMatrix_21 K hForAllDataIdentity α)).1 (Q' α) (hQ' α).1 (hQ' α).2
  have hLogBound_106 : ∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : NeZeroFamZModCellData w sc q' (fun m μ => min (ofApply h η K α m μ) θ), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro q' _ h1 h2 α
    rw [← hMatrixEqMin K α]
    exact (hsup _ (hMatrixEqBy_58 K hForAllDataIdentity α)).2 q' (hLogBound_56.trans h1) h2
  have hLogEqBy_246 : lo + ((caImpl : ℝ) + 30) * Real.log sc.T ≤ U := by
    have hc : (caImpl : ℝ) ≤ ((max (max cbImpl cc) caImpl : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have := mul_le_mul_of_nonneg_right hc hLogBound_37
    linarith
  have hLogEqBy_210 : ((caImpl : ℝ) + 30) * Real.log sc.T ≤ U := by
    obtain ⟨α⟩ := (inferInstance : Nonempty σ)
    have hc : (caImpl : ℝ) ≤ ((max (max cbImpl cc) caImpl : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have h1 : sc.T ^ (max (max cbImpl cc) caImpl) ≤ (q₂ α : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg hT0Impl.le _)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q₃ α)))) (hScHn α)
    have h2 : (q₂ α : ℝ) ≤ q α := hcast 4 (Nat.cast_nonneg _) (qInProof_12 α)
    have h3 : Real.log (sc.T ^ (max (max cbImpl cc) caImpl)) ≤ Real.log (q α) :=
      Real.log_le_log (pow_pos hT0Impl _) (h1.trans h2)
    rw [Real.log_pow] at h3
    have := mul_le_mul_of_nonneg_right hc hLogBound_37
    linarith [hq α]
  have hOfApplyIdentity_25 := hca (p := ofApply h η K) hT hσ hU hθ hLogEqBy_246 hLogEqBy_210 u hex hLogBound_106 hAlgebraMapIffValuation
  have hOfApplyIdentity_15 : (fun α j μ => ofApply h η K α j μ - θ) = ofApply h η P := by
    funext α; exact hOfApplyIdentity_18 α
  have hOfApplyIdentity_17 : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) (univCard θ u) lo (U - 10 * Real.log sc.T) (δ + 3 * ResidueFamilyEstimates.oneInProof sc 4) :=
    hOfApplyIdentity_15 ▸ hOfApplyIdentity_25
  have hUnivCardEqBy : ∀ α (minInProof_12 : NeZeroFamZModCellData w sc (q₂ α) (ofApply h η P α)), ResidueFamilyEstimates.NeZeroSubmoduleZModData minInProof_12 →
      CondSuccCondition (univCard θ (ζ' α).toFamImpl) minInProof_12.toFamImpl (ResidueFamilyEstimates.oneInProof sc 4) := by
    intro α
    set N : ℕ := ⌈sc.T ^ 10⌉₊ with hN
    have hN1 : sc.T ^ 10 ≤ (N : ℝ) := Nat.le_ceil _
    have hN2 : (N : ℝ) ≤ 2 * sc.T ^ 10 := by
      have := Nat.ceil_lt_add_one (pow_nonneg hT0Impl.le 10 : (0 : ℝ) ≤ sc.T ^ 10)
      linarith [hMaxIdentity 10]
    have hNpos : 0 < N := Nat.ceil_pos.mpr (pow_pos hT0Impl 10)
    haveI : NeZero (Q α * N) := ⟨Nat.mul_ne_zero (NeZero.ne _) hNpos.ne'⟩
    have hAevalGtElim := hpos (Q α)
    have hNLeP : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hPowEqBy_734 : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * N : ℕ) : ℝ) := by
      push_cast; exact mul_le_mul_of_nonneg_left hN1 hAevalGtElim.le
    have hLogBound_38 : Real.log (N : ℝ) ≤ Real.log 2 + 10 * Real.log sc.T := by
      calc Real.log (N : ℝ) ≤ Real.log (2 * sc.T ^ 10) := Real.log_le_log hNLeP hN2
        _ = Real.log 2 + 10 * Real.log sc.T := by
          rw [Real.log_mul (by norm_num) (pow_pos hT0Impl 10).ne', Real.log_pow]; push_cast; ring
    have hLogEqLogLeLog_9 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) hT2Impl
    have hLogIdentity_140 : Real.log ((Q α * N : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
      rw [Nat.cast_mul, Real.log_mul hAevalGtElim.ne' hNLeP.ne']
      linarith [(hQ α).2]
    have hLogEqBy_306 : lo ≤ Real.log ((Q α * N : ℕ) : ℝ) := by
      have hHNposIdentity : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
      rw [Nat.cast_mul, Real.log_mul hAevalGtElim.ne' hNLeP.ne']
      linarith [(hQ α).1, Real.log_nonneg hHNposIdentity]
    have hOfApplyIdentity_24 : Nonempty (w.AtTopMeasureCondition sc (Q α * N) (ofApply h η P' α)) :=
      (hsup _ (sumPiEquivProdPiInProof_2 α)).1 (Q α * N) hLogEqBy_306 hLogIdentity_140
    have hMinEqBy_5 : Nonempty (w.AtTopMeasureCondition sc (Q α * N) (fun j μ => min (ofApply h η P' α j μ) θ)) := by
      rw [← hOfApplyEqMin α]; exact (hsup _ (hMatrixIdentity_78 α)).1 (Q α * N) hLogEqBy_306 hLogIdentity_140
    have hfH : Nonempty (w.AtTopMeasureCondition sc (Q α)
        ((1 / 2 : ℝ≥0) • (ofApply h η P' α + fun j μ => min (ofApply h η P' α j μ) θ))) := by
      rw [← hCardBoundEqBy_2 α]; exact (hsup _ (hMatrixIdentity_85 α)).1 (Q α) (hQ α).1 (hLogIdentity_369 α)
    have hCLeH : ∃ lamInProof_89 : NeZeroFamZModCellData w sc (q₂ α)
        ((1 / 2 : ℝ≥0) • (ofApply h η P' α + fun j μ => min (ofApply h η P' α j μ) θ)), ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_89 := by
      rw [← hCardBoundEqBy_2 α]; exact (hsup _ (hMatrixIdentity_85 α)).2 (q₂ α) (hLogIdentity_382 α) (hLogIdentity_36 α)
    have key : ∀ (b : ℕ → ℝ → ℝ≥0), (fun j μ => ofApply h η P' α j μ - θ) = b →
        ∀ minInProof_12 : NeZeroFamZModCellData w sc (q₂ α) b, ResidueFamilyEstimates.NeZeroSubmoduleZModData minInProof_12 → CondSuccCondition (univCard θ (ζ' α).toFamImpl) minInProof_12.toFamImpl (ResidueFamilyEstimates.oneInProof sc 4) := by
      intro b hb minInProof_12 minInProof_13
      subst hb
      obtain ⟨hMinGt_3, hValueNeZero_28⟩ := hLogBound_114 α (q₂ α) (hLogIdentity_382 α) (hLogIdentity_36 α)
      exact hcc (w := w) (sc := sc) (q := q₂ α) (q' := q₃ α) (Q := Q α) (a := ofApply h η P' α) (θ := θ)
        hT hθ (qInProof_2 α) (hPowIdentity_780 α) (hPowIdentity_674 α) (hLogLePow_12 α) (hOfApplyIdentity_23 α) (hMinIdentity_10 α) (hOfApplyIdentity_21 α)
        (hLogBound_114 α (q₃ α) (qInProof_9 α) (hLogIdentity_202 α)) (Q₂ := Q α * N) hPowEqBy_734 (hLogIdentity_140.trans hU) hOfApplyIdentity_24 hMinEqBy_5 hfH hCLeH
        (hζ' α) hValueNeZero_28 minInProof_13
    exact key _ (hOfApplyIdentity_13 α)
  have hOfApply : ∀ ζ : ∀ α, NeZeroFamZModCellData w sc (q₂ α) (ofApply h η P α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le zMod_2 (univCard θ u) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
        ((δ' + 4 * ResidueFamilyEstimates.oneInProof sc 4) * Real.sqrt (Fintype.card σ)) := by
    intro ζ hζ
    have h1 := actUnivCard (hle ζ' hζ') θ
    have valuationAlgebraMap_5 : CondSuccCondition (univCard θ (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl)) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
        (ResidueFamilyEstimates.oneInProof sc 4 * Real.sqrt (Fintype.card σ)) := by
      intro X hX
      rw [univCardEqFam θ (fun α => (ζ' α).toFamImpl) X hX, ← hNNRealEqBy]
      exact (CondSuccCondition.productSubmodules (e := fun _ => ResidueFamilyEstimates.oneInProof sc 4) fun α => hUnivCardEqBy α (ζ α) (hζ α)) X hX
    refine actInProof (actInProof_2 h1 valuationAlgebraMap_5) ?_
    have h0 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 4 * Real.sqrt (Fintype.card σ) := mul_nonneg hCeNonneg.le (Real.sqrt_nonneg _)
    have e : (δ' + 4 * ResidueFamilyEstimates.oneInProof sc 4) * Real.sqrt (Fintype.card σ) =
        δ' * Real.sqrt (Fintype.card σ) + 4 * (ResidueFamilyEstimates.oneInProof sc 4 * Real.sqrt (Fintype.card σ)) := by ring
    rw [e]
    linarith
  have hLtOfLtOfLeIdentity_21 : 0 < realInProof_39 := lt_of_lt_of_le (one_div_pos.mpr (by linarith [hAddLeFoldl.hPowBound_6])) hAddLeFoldl.hLe_9
  have hL0Impl : 0 ≤ 1 + Real.log (s / realInProof_39) := by
    have h1 : 1 ≤ s / realInProof_39 := (one_le_div hLtOfLtOfLeIdentity_21).mpr (le_trans hAddLeFoldl.hOneBound hs1)
    have := Real.log_nonneg h1
    linarith
  have hOneLeExp : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hValuePos_26 : (0 : ℝ) ≤ θ := θ.2
  have hp1 : 0 ≤ (θ : ℝ) * s * (1 + Real.log (s / realInProof_39)) := mul_nonneg (mul_nonneg hValuePos_26 (by linarith)) hL0Impl
  have hp2 : 0 ≤ s * (1 + Real.log (s / realInProof_39)) := mul_nonneg (by linarith) hL0Impl
  have eRImpl : 20 * ((θ : ℝ) + 1) * s * (1 + Real.log (s / realInProof_39)) =
      20 * ((θ : ℝ) * s * (1 + Real.log (s / realInProof_39))) + 20 * (s * (1 + Real.log (s / realInProof_39))) := by ring
  have hR : R ≤ S₁ := by linarith
  have hR' : R + 20 * θ * s * (1 + Real.log (s / realInProof_39)) + 1 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / realInProof_39)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / realInProof_39))) := by ring
    linarith
  have hMatrixZModEqZMod : 0 ≤ S₁ ^ 6 * Real.log SubmoduleSystemMatrixCondition :=
    mul_nonneg (pow_nonneg (by linarith [hAddLeFoldl.hPowBound_6]) _) (Real.log_nonneg (by linarith [hAddLeFoldl.hPowLeS]))
  have hD : D ≤ SubmoduleSystemMatrixCondition / 10 ^ 9 := by linarith
  have hH : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ s ^ 2 := by
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    exact logInProof_150
  have hInsertEqUniv_2 := rationalPointUnivCard hAddLeFoldl θ (hOneLeExp.trans (by linarith)) hs1 hsS hH hR hR' hD logHeightLeNum
  have getDInProof_2 : sc.e ≤ (sc.T ^ cbImpl)⁻¹ := le_trans he (inv_anti₀ (pow_pos hT0Impl _) (hPowEqPowLePowRight_66 ((le_max_left cbImpl cc).trans (le_max_left _ _))))
  have hRb : R + 20 * θ * s * (1 + Real.log (s / realInProof_39)) + 1 + 20 * s * (1 + Real.log (s / realInProof_39)) + 2 ≤ S₁ := by
    have e2 : 20 * (θ : ℝ) * s * (1 + Real.log (s / realInProof_39)) = 20 * ((θ : ℝ) * s * (1 + Real.log (s / realInProof_39))) := by ring
    have e3Impl : 20 * s * (1 + Real.log (s / realInProof_39)) = 20 * (s * (1 + Real.log (s / realInProof_39))) := by ring
    linarith
  have hLogEqBy_204 : NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U - 10 * Real.log sc.T + 30 * Real.log sc.T) zc := by
    intro X hX
    exact ⟨fun Q' _ h1 h2 => (hsup X hX).1 Q' h1 (by linarith), fun q' _ h1 h2 => (hsup X hX).2 q' h1 (by linarith)⟩
  have hUbImpl : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hqb : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U - 10 * Real.log sc.T := fun α => by
    linarith [hq α]
  have hQb : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
    fun α => ⟨(hQ α).1, by linarith [(hQ α).2]⟩
  obtain ⟨st, hQInProof_14, hQInProof_12⟩ := hcb (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀) (k₁ := k₁)
    (lo := lo) (U := U - 10 * Real.log sc.T) (zc := zc) (P := P) (q := q) (q₂ := q₂) (q'' := q'') (Q := Q)
    (R := R + 20 * θ * s * (1 + Real.log (s / realInProof_39)) + 1) (D := D + S₁ ^ 6 * Real.log SubmoduleSystemMatrixCondition)
    (o := o + (2 * θ + 3) * realInProof_39) (δ := δ + 3 * ResidueFamilyEstimates.oneInProof sc 4) (δ' := δ' + 4 * ResidueFamilyEstimates.oneInProof sc 4) (S := S) (Λ := Λ)
    (e₀ := e₀) (SubmoduleSystemMatrixCondition := SubmoduleSystemMatrixCondition) (S₁ := S₁) (realInProof_39 := realInProof_39) (mulIdentity := mulIdentity) (s := s)
    (univCard θ u) hT getDInProof_2 hLogEqBy_204 hMatrixIdentity_10 hσ hSqrtEqOneLeSqrt hMulIdentityEqSqrt transvectionInProof_6 hUbImpl hqb qInProof_8 qInProof_12 qInProof_10 hqQ hQb hInsertEqUniv_2 hOfApplyIdentity_17 sqrtLog_7 hOfApply
    (univCard_4 θ hmodImpl) hAddLeFoldl hs1 hsS logInProof_150 hRb hDS
  have hDimEqDimBound : ResidueFamilyEstimates.artinLSeries_4 sc ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
    unfold ResidueFamilyEstimates.artinLSeries_4 ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hOfApplyEqBy : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) st.y lo (U - 20 * Real.log sc.T) (δ + 4 * ResidueFamilyEstimates.oneInProof sc 4) := by
    intro Q' _ h1 h2 J
    have h2' : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - 10 * Real.log sc.T - 10 * Real.log sc.T :=
      fun α => ⟨(h2 α).1, by linarith [(h2 α).2]⟩
    exact actInProof (hQInProof_12 Q' h1 h2' J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨{ ζ := st.ζ, good := st.good, y := st.y, rat := ?_, isOpenMemTarget := st.isOpenMemTarget }, hQInProof_14, hOfApplyEqBy⟩
  have hr := st.rat
  convert hr using 1 <;> ring

end ArtinLSeries.CutOutInWeightImpl
