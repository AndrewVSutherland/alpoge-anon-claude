module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.OrderReductionHypotheses
public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroLog
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.OrderReduction.ActAevalIff
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.RampProfiles.MatrixIdentity
public import P.ResidueBoxFamilies.RampProfiles.ExistsMatrixSubring
public import P.ResidueBoxFamilies.RampProfiles.EqvFam
public import P.ResidueBoxFamilies.RampProfiles.BoxCarrier

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PowLeNamesTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

private theorem yIdentity_27 {w : PairMemDomUpperData} {Γ : Type} [Fintype Γ] {ξ ζ : FamImpl w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  simp only at h
  subst h
  rfl

private theorem bijectiveGt_3 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => zMod_2 a d := by
  refine ⟨fun a a' h => ?_, fun b => ⟨fun α => b α - ((d α).val : ZMod (Q α)), ?_⟩⟩
  · funext α
    have := congrFun h α
    simp only [zMod_2] at this
    exact add_right_cancel this
  · funext α
    simp only [zMod_2, sub_add_cancel]

private abbrev boxInProof_11 {σ : Type} {q₁ q₁' q₃ : ℕ} (d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))
    (c : Box fun _ : σ => q₃) : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') :=
  (d.1, zMod_2 d.2 c)

private theorem bijectiveGtBox {σ : Type} {q₁ q₁' q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun d : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') => boxInProof_11 d c := by
  have hb := bijectiveGt_3 (Q := fun _ : σ => q₁') c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [boxInProof_11, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem bijectiveGt_5 {σ : Type} {q q₂ q₃ : ℕ} (c : Box fun _ : σ => q₃) :
    Function.Bijective fun p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂) => boxInProof_17 p c := by
  have hb := bijectiveGt_3 (Q := fun _ : σ => q₂) c
  refine ⟨fun d d' h => ?_, fun e => ?_⟩
  · simp only [boxInProof_17, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hb.1 h.2)
  · obtain ⟨u, hu⟩ := hb.2 e.2
    exact ⟨(e.1, u), Prod.ext rfl hu⟩

private theorem powBoundInProof_470 {T τ S : ℝ} (hT : 2 ≤ T) (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ (T ^ 9)⁻¹) (hS : S ≤ T)
    (hS0 : 0 ≤ S) : ZeroFreeHalfPlane.toFunToLex τ S ≤ (T ^ 2)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  unfold ZeroFreeHalfPlane.toFunToLex
  have ltTransPolynomialIdentityLt : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 6)⁻¹ := by
    have h1 : τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow inlInProof_57 hτ (by norm_num)
    have h2 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ ((27 : ℝ) / 4))⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
      norm_num
    have e6 : T ^ (6 : ℝ) = T ^ (6 : ℕ) := by exact_mod_cast Real.rpow_natCast T 6
    have h3 : (T ^ ((27 : ℝ) / 4))⁻¹ ≤ (T ^ 6)⁻¹ := by
      apply inv_anti₀ (by positivity)
      rw [← e6]
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    linarith
  have hSMembership_3 : τ * S ≤ (T ^ 8)⁻¹ := by
    calc τ * S ≤ (T ^ 9)⁻¹ * T := mul_le_mul hτ hS hS0 (by positivity)
      _ = (T ^ 8)⁻¹ := by field_simp
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  set u : ℝ := (T ^ 2)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hPowIdentity_10 : u ≤ 1 / 4 := by
    rw [hu, inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have e6 : (T ^ 6)⁻¹ = u ^ 3 := by rw [hu, inv_pow, ← pow_mul]
  have e8 : (T ^ 8)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [e6] at ltTransPolynomialIdentityLt
  rw [e8] at hSMembership_3
  nlinarith [pow_pos hu0 2, pow_pos hu0 3, pow_pos hu0 4]

private theorem powLeMul_45 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {neZeroSubring τ : ℝ}
    (hΛ : neZeroSubring ≤ sc.T ^ (1 / 100 : ℝ)) (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ (sc.T ^ 9)⁻¹) {s : ℝ} (hs : 1 ≤ s) :
    2 * (neZeroSubring * ZeroFreeHalfPlane.toFunToLex ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + ResidueFamilyEstimates.oneInProof sc 3) +
        (neZeroSubring + 20) * ZeroFreeHalfPlane.toFunToLex τ (sc.T ^ (1 / 1000 : ℝ)) + (4 * ResidueFamilyEstimates.oneInProof sc 4 + ResidueFamilyEstimates.oneInProof sc 1) * s ≤
      ResidueFamilyEstimates.oneInProof sc 9 * s := by
  have hmarkedImpl : (100 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 3)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hPowEqBy_637 : (11 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    rw [h2] at h1
    exact le_trans (by norm_num) h1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hle1 : ∀ {x : ℝ}, x ≤ 1 → sc.T ^ x ≤ sc.T := fun hx => by
    simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hx
  have hS : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := hle1 (by norm_num)
  have hS0 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have hKBound_5 := powBoundInProof_470 (by linarith) (by positivity) le_rfl hS hS0
  have hAevalDistinct_4 := powBoundInProof_470 (by linarith) inlInProof_57 hτ hS hS0
  have hPowBound_91 : neZeroSubring ≤ sc.T := le_trans hΛ (hle1 (by norm_num))
  have hPowEqSqrtNonneg_3 : (0 : ℝ) ≤ ZeroFreeHalfPlane.toFunToLex ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have hPowEqSqrtNonneg_2 : (0 : ℝ) ≤ ZeroFreeHalfPlane.toFunToLex τ (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_nonneg _
  have hPowEqOneDiv : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by field_simp
  have hA : neZeroSubring * ZeroFreeHalfPlane.toFunToLex ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T⁻¹ := by
    rw [← hPowEqOneDiv]; exact mul_le_mul hPowBound_91 hKBound_5 hPowEqSqrtNonneg_3 hT0Impl.le
  have hB : (neZeroSubring + 20) * ZeroFreeHalfPlane.toFunToLex τ (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * sc.T⁻¹ := by
    rw [← hPowEqOneDiv, ← mul_assoc]; exact mul_le_mul (by linarith) hAevalDistinct_4 hPowEqSqrtNonneg_2 (by linarith)
  have hErrBound : ∀ k : ℕ, ResidueFamilyEstimates.oneInProof sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun _ => rfl
  have hBijectiveKerEqSpanEq : ∀ k : ℕ, k ≤ 4 → ResidueFamilyEstimates.oneInProof sc k ≤ ResidueFamilyEstimates.oneInProof sc 4 := fun k hk => by
    rw [hErrBound, hErrBound]
    apply Real.rpow_le_rpow_of_exponent_le coefficientNormInProof
    apply neg_le_neg
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hTe : sc.T⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
    rw [hErrBound, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have h11Impl : 11 * ResidueFamilyEstimates.oneInProof sc 4 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    have hp : (11 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) :=
      le_trans hPowEqBy_637 (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
    rw [hErrBound, hErrBound]
    calc 11 * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) ≤
          sc.T ^ ((1 / 3 : ℝ) ^ 4 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [← Real.rpow_add hT0Impl]; ring_nf
  have he1 := hBijectiveKerEqSpanEq 1 (by norm_num)
  have hExpIdentity_2 := hBijectiveKerEqSpanEq 3 (by norm_num)
  have he0 : (0 : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 1 := by rw [hErrBound]; positivity
  have hMulIdentity_25 : (0 : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 3 := by rw [hErrBound]; positivity
  have hInvPosIdentity : (0 : ℝ) ≤ sc.T⁻¹ := by positivity
  have hs0 : (0 : ℝ) ≤ s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hs (add_nonneg (add_nonneg hInvPosIdentity hMulIdentity_25) hInvPosIdentity)]

private theorem powBoundInProof_1695 {ce c : ℕ} (hce : 20 ≤ ce) (hc : 3000 ≤ c) {Θ B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {M : ℕ} (hS : RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h) (hst : PowLeNamesEtaBoxData c Θ sc h η M) :
    ResidueFamilyEstimates.TendstoNhdsCondition sc ∧ Θ ≤ sc.T ^ (1 / 1000 : ℝ) ∧ Θ * (sc.T ^ 10)⁻¹ ≤ (sc.T ^ 9)⁻¹ ∧ 1 ≤ sc.T := by
  have hLe_50 : (100 : ℝ) ≤ Θ := hst.ge
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hLe_50
  have hpowImpl : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 hc) hst.pow_le
  have hPowBound_3 : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneStrictBound_2 (by norm_num)) hpowImpl
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans hOneStrictBound_2 hPowBound_3
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hkeyImpl : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ := by linarith
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hT0Impl.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)) hpowImpl
  refine ⟨⟨?_, le_trans hst.oneLeMulOfOneLeOfOneLe hkeyImpl, ?_⟩, hkeyImpl, ?_, coefficientNormInProof⟩
  · calc (10 : ℝ) ^ 5000 ≤ (10 : ℝ) ^ 6000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (100 : ℝ) ^ 3000 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
      _ ≤ Θ ^ 3000 := pow_le_pow_left₀ (by norm_num) hLe_50 _
      _ ≤ sc.T := hpowImpl
  · rw [hS.fderivEqElim, Real.rpow_neg hT0Impl.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hce)
  · calc Θ * (sc.T ^ 10)⁻¹ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hPowBound_3 (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp

theorem existsNeZeroMatrix_3 (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 : ℕ) (C : ℝ), ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → MatrixInProof)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    OrderReductionHypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em →
    ∀ Y : NeZeroMatrixSubringBoxData w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5 neZeroSubring em,
    ∀ ζ : ∀ α, NeZeroFamZModCellData w sc q₃ ((b α).of_applyInProof h η), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le boxInProof_17 (ResidueFamilyEstimates.famZMod_4 (1 / 2) (fun _ : σ => q₂) Y.y) (FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))
        ((C * δ₁ + C * em + ResidueFamilyEstimates.oneInProof sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨hBox_25, hJImpl⟩ := CeilNonnegNonemptyOfSumNeZeroTheory.existsMatrixSubring hH
  obtain ⟨hMatrixIdentity_241, hM⟩ := matrixIdentity_262 hH
  refine ⟨max (max hBox_25 hMatrixIdentity_241) 20, 3, fun ce hce => ?_⟩
  obtain ⟨subringInProof_20, hcJ⟩ := hJImpl ce (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hce)
  obtain ⟨countableMvPolynomial, hcM⟩ := hM ce (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hce)
  refine ⟨max (max subringInProof_20 countableMvPolynomial) 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y ζ hζ
  obtain ⟨hT, hPowBound_3, hPowEqLeTrans_24, coefficientNormInProof⟩ :=
    powBoundInProof_1695 (le_trans (le_max_right _ _) hce) (le_trans (le_max_right _ _) hc) H.isDedekindDomainNeIsIntegral H.step
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans H.step.names hPowBound_3
  have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hle : ∀ {u v : ℕ}, (u : ℝ) * sc.T ^ 10 ≤ v → (u : ℝ) ≤ v := fun h' =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hExpBound_10) h'
  have hLeTransIdentity_80 : (q₃ : ℝ) ≤ q₁' := hle H.hPowBound_39
  have hLeTransIdentity_65 : (q₁' : ℝ) ≤ q₁ := hle H.hPowBound_49
  have hLeTransIdentity_10 : (q₁ : ℝ) ≤ q := hle H.hPowLeQ
  have differentiableOnEqExp : ∀ (u : ℕ) [NeZero u], (u : ℝ) ≤ q → Real.log u ≤ sc.T ^ (1 / 1000 : ℝ) := fun u _ hu => by
    have hu0 : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne u))
    exact le_trans (Real.log_le_log hu0 hu) (le_trans H.hCardBound hPowBound_3)
  have idealInProof_4 := hcJ c (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o e U δ δ₁ subringInProof_5 neZeroSubring em H
  have J₁ : ∀ α, w.AtTopMeasureCondition sc q₁ ((b α).of_applyInProof h η) := fun α =>
    (idealInProof_4 α q₁ (le_trans hLeTransIdentity_80 hLeTransIdentity_65) hLeTransIdentity_10).some
  have J₁' : ∀ α, w.AtTopMeasureCondition sc q₁' ((b α).of_applyInProof h η) := fun α =>
    (idealInProof_4 α q₁' hLeTransIdentity_80 (le_trans hLeTransIdentity_65 hLeTransIdentity_10)).some
  have J₀ : ∀ α, w.AtTopMeasureCondition sc q ((b α).of_applyInProof h η) := fun α =>
    (idealInProof_4 α q (le_trans hLeTransIdentity_80 (le_trans hLeTransIdentity_65 hLeTransIdentity_10)) le_rfl).some
  choose ζ₁ boxInProof_39 hζ₁ using fun α => ResidueFamilyEstimates.existsOneDivInvAnti hT (differentiableOnEqExp q₁ hLeTransIdentity_10) (J₁ α)
  choose hGInProof leTransInProof_14 subringInProof_516 using fun α => ResidueFamilyEstimates.existsOneDivInvAnti hT (differentiableOnEqExp q₁' (le_trans hLeTransIdentity_65 hLeTransIdentity_10)) (J₁' α)
  have h1 := ResidueFamilyEstimates.zMod_128 (q := fun _ : σ => q) (q' := fun _ : σ => q₂) (q₁ := fun _ : σ => q₁)
    (q₁' := fun _ : σ => q₁') (1 / 2) Y.y _ (Y.upper ζ₁ hζ₁) Y.mod hT hσ (fun _ => H.hPowLeQ)
    (fun _ => H.hPowBound_40) (fun _ => H.hPowBound_49)
  have hq4 : (q₁' : ℝ) * sc.T ^ 4 ≤ q₁ := le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (Nat.cast_nonneg _)) H.hPowBound_49
  have h2 := FamilyOperations.actInProof_2 h1 (CoeInjLeOneTheory.famZModGtCard (q := fun _ : σ => q₁)
    (q' := fun _ : σ => q₁') (Q := fun _ : σ => q) hT hσ ζ₁ hGInProof hζ₁ subringInProof_516 (fun _ => hq4) (fun _ => H.hPowLeQ)
    (fun _ => differentiableOnEqExp q le_rfl) J₀ J₁ J₁')
  have hfc : ∀ α, Le (ResidueFamilyEstimates.zMod_29 q₁' q₃) (hGInProof α).toFamImpl (ζ α).toFamImpl (ResidueFamilyEstimates.oneInProof sc 1) := fun α => by
    rw [leTransInProof_14 α]
    exact ResidueFamilyEstimates.zMod_52 (fun _ _ => le_rfl) (J₁' α) (J₁' α) H.hPowBound_49 (differentiableOnEqExp q₁ hLeTransIdentity_10) (J₁ α) (hζ α)
      H.hPowBound_39 (differentiableOnEqExp q₁' (le_trans hLeTransIdentity_65 hLeTransIdentity_10)) hT
  have hpi : Le zMod_2 (FamImpl.productSubmodules fun α => (hGInProof α).toFamImpl) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
      (Real.sqrt (∑ _α : σ, ResidueFamilyEstimates.oneInProof sc 1 ^ 2)) := FamilyOperations.actGt_2 hfc
  have hcmImpl := ActHcommTheory.actComapSubmodule (FamilyOperations.actSmul hpi (1 / 2))
    (toFunInvFunMap (Φ := Box fun _ : σ => q₁)) (act' := boxInProof_11) bijectiveGtBox (fun _ _ => rfl)
  have hpz := ActHcommTheory.actAevalIff_2 (w := w) (act := (boxInProof_11 : _ → (Box fun _ : σ => q₃) → _)) bijectiveGtBox
    (1 / 2) (Prod.fst : (Box fun _ : σ => q₁) × (Box fun _ : σ => q₁') → _) (fun _ _ => rfl)
  have haddImpl := FamilyOperations.eNNRealBound hpz hcmImpl
  have prodMulDistribHprod : FamImpl.box (FamImpl.filterLocal (1 / 2)) (FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun α => (hGInProof α).toFamImpl)) =
      FamilyOperations.add (distDistBound (1 / 2) Prod.fst (aevalIff : FamImpl w ((Box fun _ : σ => q₁) × (Box fun _ : σ => q₁'))))
        (comapSubmodule Prod.snd toFunInvFunMap (FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun α => (hGInProof α).toFamImpl))) := by
    apply yIdentity_27
    funext Z
    simp [FamImpl.box, FamImpl.famInProof_24, FamilyOperations.add, FamImpl.famInProof_4, distDistBound, aevalIff, comapSubmodule, FamImpl.comapSubmodule, FamImpl.filterLocal, FamImpl.smul]
  have hzeroImpl : FamilyOperations.add (aevalIff : FamImpl w (Box fun _ : σ => q₃)) (FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) =
      FamImpl.smul (1 / 2) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) := by
    apply yIdentity_27
    funext X
    simp [FamilyOperations.add, FamImpl.famInProof_4, aevalIff]
  rw [hzeroImpl, ← prodMulDistribHprod] at haddImpl
  have hMod := hcM c (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) Θ B x w sc h η σ q q₁ q₁' q₂ q₃
    a b m r k₀ D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em H Y
  have hCastPosIdentity_9 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁'))
  have hPowIdentity_876 : (0 : ℝ) < sc.T ^ 10 := by positivity
  have inlInProof_57 : (0 : ℝ) ≤ (Fintype.card σ : ℝ) * q₃ / q₁' := by positivity
  have hCardEqBy_69 : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ (sc.T ^ 9)⁻¹ := by
    have h3 : (q₃ : ℝ) / q₁' ≤ (sc.T ^ 10)⁻¹ := by
      rw [div_le_iff₀ hCastPosIdentity_9]
      calc (q₃ : ℝ) = q₃ * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
        _ ≤ q₁' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right H.hPowBound_39 (inv_nonneg.mpr hPowIdentity_876.le)
        _ = (sc.T ^ 10)⁻¹ * q₁' := mul_comm _ _
    calc (Fintype.card σ : ℝ) * q₃ / q₁' = (Fintype.card σ : ℝ) * ((q₃ : ℝ) / q₁') := mul_div_assoc _ _ _
      _ ≤ Θ * (sc.T ^ 10)⁻¹ :=
          mul_le_mul H.step.names h3 (by positivity) (le_trans (by norm_num) H.step.ge)
      _ ≤ _ := hPowEqLeTrans_24
  have hτ1 : (Fintype.card σ : ℝ) * q₃ / q₁' ≤ 1 := le_trans hCardEqBy_69 (inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof))
  have hW := ValAddOfLtValCastOfLtTheory_2.univLeCard_3 (σ := σ) q q₂ q₁ q₁' q₃ (by exact_mod_cast hLeTransIdentity_80)
  have h3 := FamilyOperations.actMemRange (act := ResidueFamilyEstimates.zMod_107) (boxInProof_11 := boxInProof_11) (hMap_295 := boxInProof_17) h2 haddImpl bijectiveGt_5 inlInProof_57 hτ1
    (by convert hW) hMod
  refine FamilyOperations.actInProof h3 ?_
  have hs1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) := by
    have : (1 : ℝ) ≤ Fintype.card σ := by
      have := Fintype.card_pos_iff.mpr H.nonempty
      exact_mod_cast this
    exact Real.one_le_sqrt.mpr this
  have hUnfoldIdentity_2 : (0 : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 1 := Real.rpow_nonneg (by linarith) _
  have hsq : Real.sqrt (∑ _α : σ, ResidueFamilyEstimates.oneInProof sc 1 ^ 2) = ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hUnfoldIdentity_2,
      mul_comm]
  have htail := powLeMul_45 hT H.hPowBound_34 inlInProof_57 hCardEqBy_69 hs1
  rw [hsq]
  rw [H.hSubringEqPow]
  have hem := mul_le_mul_of_nonneg_left hs1 H.hEmNonneg
  have hd := mul_nonneg H.hValueNonneg_10 (le_trans zero_le_one hs1)
  norm_num
  nlinarith [htail, hem, hd]

end ArtinLSeries.RampProfiles.PowLeNamesTheory
