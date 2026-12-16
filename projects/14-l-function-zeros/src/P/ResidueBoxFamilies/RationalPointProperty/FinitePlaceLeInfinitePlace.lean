module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix
public import P.BoxTileEstimates.SaturatedSystems.AdjugateEqPerm
public import P.ResidueBoxFamilies.RationalPointProperty.ExistsNeZeroLog2
public import P.ResidueBoxFamilies.RationalPointProperty.RangeIoiGe
public import P.ResidueBoxFamilies.RationalPointProperty.LogIdentity
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.RationalPointProperty.Mono
public import P.ResidueBoxFamilies.RationalPointProperty.LogBound2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.Filter ArtinLSeries.CoefficientNets

theorem sqrtBound_66 (A : ℝ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : UltrafilterTendstoAtTopRepData) (Θ M : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    1 ≤ M → ResidueFamilyEstimates.oneInProof sc 6 + 2 * (Θ ^ (-(A + 1)) * Real.sqrt M) ≤ Θ ^ (-A) * Real.sqrt M := by
  refine ⟨⌈729 * (|A| + 1)⌉₊, fun c hc sc Θ M hΘ hT hM => ?_⟩
  have hFrameIdentity_4 : 0 < Θ := by linarith
  have hOneStrictBound_2 : 1 ≤ Θ := by linarith
  have hsq : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM
  have hCNotMemAdjoin : 729 * (A + 1) ≤ (c : ℝ) :=
    le_trans (by linarith [le_abs_self A] : 729 * (A + 1) ≤ 729 * (|A| + 1)) (le_trans (Nat.le_ceil _) (by exact_mod_cast hc))
  have hu : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos hFrameIdentity_4 _
  have hsplit : Θ ^ (-(A + 1)) = Θ ^ (-A) / Θ := by
    rw [neg_add, Real.rpow_add hFrameIdentity_4, Real.rpow_neg_one, div_eq_mul_inv]
  have hErrBound : ResidueFamilyEstimates.oneInProof sc 6 ≤ Θ ^ (-(A + 1)) := by
    unfold ResidueFamilyEstimates.oneInProof
    have hLtOfLtOfLeIdentity : 0 < Θ ^ c := pow_pos hFrameIdentity_4 c
    have hPowEqPowLePowRight_69 : ((1 / 3 : ℝ) ^ 6) = 1 / 729 := by norm_num
    calc sc.T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
          Real.rpow_le_rpow_of_nonpos hLtOfLtOfLeIdentity hT (by norm_num)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 6))) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4.le]
      _ ≤ Θ ^ (-(A + 1)) := Real.rpow_le_rpow_of_exponent_le hOneStrictBound_2 (by rw [hPowEqPowLePowRight_69]; linarith)
  rw [hsplit] at hErrBound ⊢
  have hvImpl : Θ ^ (-A) / Θ ≤ Θ ^ (-A) / 100 := div_le_div_of_nonneg_left hu.le (by norm_num) hΘ
  have h1 : Θ ^ (-A) / Θ * Real.sqrt M ≤ Θ ^ (-A) / 100 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right hvImpl (by linarith)
  have h2 : Θ ^ (-A) / 100 ≤ Θ ^ (-A) / 100 * Real.sqrt M := le_mul_of_one_le_right (by positivity) hsq
  have h3 : 0 ≤ Θ ^ (-A) * Real.sqrt M := mul_nonneg hu.le (by linarith)
  have h4 : Θ ^ (-A) / 100 * Real.sqrt M = Θ ^ (-A) * Real.sqrt M / 100 := by ring
  linarith

theorem finitePlaceLeInfinitePlace (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) (hT : ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ CsImpl cs : ℕ, ∀ A : ℝ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData)
    (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N], ∀ hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R,
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), InjectiveMatrixCondition CsImpl 𝓔 N →
      ∀ e : ℕ, (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * (h * sc.T) ^ c ≤ 2 ^ e → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
        e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (2 ^ e) ((matrixInProof_128 η m α.2).of_applyInProof h η),
        Le (matrixZMod_14 𝓔 N (2 ^ e)) (FamImpl.smul (m : ℝ≥0) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R)
          (Θ ^ (-A) * Real.sqrt (Fintype.card (matrixInProof_2 κ m))) := by
  obtain ⟨hScIdentity_24, hL3⟩ := BoxNeZeroTheory.rangeIoiGe_2 hH
  obtain ⟨hPowBound_159, hL2⟩ := BoxNeZeroTheory.existsNeZeroLog_14 hH hT
  refine ⟨max hScIdentity_24 hPowBound_159, fun ce hce CsImpl cs A => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hL3 ce (le_trans (le_max_left _ _) hce) CsImpl
  obtain ⟨C₂, hC₂⟩ := hL2 ce (le_trans (le_max_right _ _) hce) (A + 1)
  obtain ⟨c₁, hc₁⟩ := hC₁ (max C₁ C₂) (le_max_left _ _)
  obtain ⟨c₂, hc₂⟩ := hC₂ (max C₁ C₂) (le_max_right _ _)
  obtain ⟨c₃, hc₃⟩ := BaseCeilLtAddOneTheory.logBound_291 hH ce (max C₁ C₂)
  obtain ⟨c₄, hc₄⟩ := sqrtBound_66 A
  refine ⟨max C₁ C₂, max (max c₁ c₂) (max (max c₃ c₄) 4), ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS 𝓔 hE e hpowImpl hlo hupImpl J
  have hx : 0 ≤ x := (Nat.ceil_pos.mp
    (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : 0 < 2) hS.hLe_33) hS.isDedekindDomainNeIsIntegral.addBound_6)).le
  have hMaxEqLeTrans_3 : c₁ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMaxEqLeTrans_4 : c₂ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMaxIdentity_47 : c₃ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hMaxIdentity_2 : c₄ ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc4Impl : 4 ≤ max (max c₁ c₂) (max (max c₃ c₄) 4) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hη := hS.hη
  have hLogBound_55 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.leTransLe])
  have hi₀ : ((⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg (max C₁ C₂)) hLogBound_55) hη.le)
    have h2 := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
    linarith [hS.existsCongr]
  obtain ⟨transvectionInProof_6, q, hq, hq₁, hq₂, ⟨J₀⟩⟩ := hc₃ _ hMaxIdentity_47 B x w sc h η ε Θ m κ kl hMap N R hS _ hi₀ e hupImpl
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by linarith [hS.leTransLe])) hS.hPowBound_11
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hS.isDedekindDomainNeIsIntegral.hPowLeH
  have h2InProof_5 : (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * sc.T ^ 4 ≤ 2 ^ e := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hpowImpl
    calc sc.T ^ 4 ≤ sc.T ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) := pow_le_pow_right₀ coefficientNormInProof hc4Impl
      _ ≤ (h * sc.T) ^ (max (max c₁ c₂) (max (max c₃ c₄) 4)) :=
          pow_le_pow_left₀ (by linarith) (by nlinarith) _
  have SubmoduleFinrankCondition := hc₁ B x w sc h η ε Θ m κ kl hMap N R (hS.mono hx le_rfl hMaxEqLeTrans_3) e q hlo hupImpl hq₁ hq₂
    (fun _ => FullImpl.rangeIndicator_2 (expMulPos h η hS.hh hS.hη hS.existsCongr _ hMap)
      fun i => if i ∈ BoxNeZeroTheory.rangeFilter_19 η ⌈((max C₁ C₂ : ℕ) : ℝ) * Real.log Θ / η⌉₊ hMap then m else 0)
    (fun _ => transvectionInProof_6) (fun _ => J₀) 𝓔 hE h2InProof_5
  have L2 := hc₂ B x w sc h η ε Θ m κ kl hMap N R (hS.mono hx le_rfl hMaxEqLeTrans_4) _ le_rfl hi₀ e q hlo hupImpl hq₁ hq₂
    (fun _ => J₀) J
  have hκ : 0 < κ := by
    rw [hS.hPowIdentity]
    exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (1 : ℝ) ≤ Fintype.card (matrixInProof_2 κ m) := by
    have : 0 < Fintype.card (matrixInProof_2 κ m) := Fintype.card_pos_iff.mpr ⟨(⟨0, hκ⟩, 0)⟩
    exact_mod_cast this
  exact actInProof (actInProof_3 (actUnivCard SubmoduleFinrankCondition (5 * m)) L2) (hc₄ _ hMaxIdentity_2 sc Θ _ hS.leTransLe hS.hPowBound_11 hcard)

end ArtinLSeries.Base
