module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.ExistsNeZeroLog3
public import P.ResidueBoxFamilies.UniformVariables.ProdEqMulProdSdiffSingletonOfMemRpowNonneg
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroLeLog
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.FamilyClosenessBounds.UnivCard
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ActHQQ
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroLog
public import P.ResidueBoxFamilies.RationalPointProperty.ExpBound2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.MPosBaseTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.Filter ArtinLSeries.CoefficientNets

theorem existsNeZeroMatrix_21 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ CsImpl cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData)
    (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N], ∀ hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R,
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), InjectiveMatrixCondition CsImpl 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (matrixInProof_2 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc Q ((matrixInProof_128 η m α.2).of_applyInProof h η),
          Le (matrixZMod_14 𝓔 N Q) (FamImpl.smul (m : ℝ≥0) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R)
            (δ * Real.sqrt (Fintype.card (matrixInProof_2 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * sc.T ^ cs ≤ N →
          ((CsImpl : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_3 hS.normLePow kl kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
          Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) e₁) →
      distLeAdd (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) S Λ e → RationalPointInProof (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) R' D o →
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α : matrixInProof_2 κ m => (matrixInProof_230 η m α.2).of_applyInProof h η) (famMatrix (w := w) 𝓔 N (toNNRealInProof_12 h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + ResidueFamilyEstimates.oneInProof sc 9) := by
  classical
  refine ⟨0, fun ce _ CsImpl cs => ?_⟩
  obtain ⟨subalgebraMatrixOfReal, hE⟩ := HjjMPosTheory.neZeroLog hH ce
  refine ⟨1, max subalgebraMatrixOfReal 20000, ?_⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS 𝓔 depInProof_133 U δ e₁ S Λ e R' D o hNLePow_3 extInProof hU2Impl hS1 hS2 hValueNonneg_23 realInProof_47 hD0 hD1
    hR1 hR2Impl hδ he₁ he ho finrankLog_3 mPos_5 mPos_4 mPos_3
  set c : ℕ := max subalgebraMatrixOfReal 20000 with hCEqAdd
  have hMulLeJ : subalgebraMatrixOfReal ≤ c := le_max_left _ _
  have hc : 20000 ≤ c := le_max_right _ _
  have hLe_50 : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hFrameIdentity_4 : (0 : ℝ) ≤ Θ := by linarith
  have hpowImpl : Θ ^ c ≤ sc.T := hS.hPowBound_11
  have hTi : ResidueFamilyEstimates.TendstoNhdsCondition sc := hS.subfieldIdentity_2
  have coefficientNormMvPolynomial : (3 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hTi.1)
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) coefficientNormMvPolynomial
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hLogBound_37 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hT0Impl]
    have := Real.exp_one_lt_d9
    linarith
  have hPowEqPowLePowRight_14 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => le_trans (pow_le_pow_right₀ hOneStrictBound_2 hk) hpowImpl
  have hy3Impl : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := PowRpowInvNatCastSetoidTheory.aLePow_5 (a := Θ ^ 3) (T := sc.T) 1000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact hPowEqPowLePowRight_14 _ (by omega))
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have hZBound_6 : Θ ^ 10 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have := PowRpowInvNatCastSetoidTheory.aLePow_5 (a := Θ ^ 10) (T := sc.T) 2000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact hPowEqPowLePowRight_14 _ (by omega))
    rwa [show ((2000 : ℕ) : ℝ)⁻¹ = (1 / 2000 : ℝ) by norm_num] at this
  have hZBound_5 : (80000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hLe_50 10)) hZBound_6
  have hyz : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hContDiffAtIdentity_5 : Real.log sc.T ≤ 2000 * sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Real.log (sc.T ^ (1 / 2000 : ℝ)) = (1 / 2000) * Real.log sc.T := Real.log_rpow hT0Impl _
    have h2 := Real.log_le_sub_one_of_pos (show 0 < sc.T ^ (1 / 2000 : ℝ) by linarith)
    linarith
  have hLogEqBy_9 : 40 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hyz, sq]
    have h1 := mul_le_mul_of_nonneg_right hZBound_5 (by linarith : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ))
    linarith
  have hy0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
  have he1 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := Real.rpow_nonneg hT0Impl.le _
  have hPowEqPowLeOne_3 : ResidueFamilyEstimates.oneInProof sc 1 ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
    simp only [ResidueFamilyEstimates.oneInProof]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hMulEqBy_130 : 2 * ResidueFamilyEstimates.oneInProof sc 6 ≤ ResidueFamilyEstimates.oneInProof sc 9 := by
    simp only [ResidueFamilyEstimates.oneInProof]
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) =
        sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := by
      rw [← Real.rpow_add hT0Impl]
      congr 1
      ring
    have hgeImpl : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hp0 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg hT0Impl.le _
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right (le_trans (by linarith : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)) hgeImpl) hp0
    linarith
  have hε0 : 0 < ε := hS.ε_pos
  have hOneStrictBound_3 : 0 < κ := by
    rw [hS.hPowIdentity]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hε0) 2)
  haveI : Nonempty (matrixInProof_2 κ m) := ⟨(⟨0, hOneStrictBound_3⟩, 0)⟩
  have hσ : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by
      simp only [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    rw [hcard]
    have hk := hS.realInProof_13
    have hm := hS.realInProof_9
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) hFrameIdentity_4
    have h6Impl : Θ + 1 ≤ Θ * Θ := by linarith [mul_le_mul_of_nonneg_right hLe_50 hFrameIdentity_4]
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left h6Impl hFrameIdentity_4) (le_of_eq (by ring))
    linarith
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (matrixInProof_2 κ m)) := by
    rw [Real.one_le_sqrt]
    have : 0 < Fintype.card (matrixInProof_2 κ m) := Fintype.card_pos
    exact_mod_cast this
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 := hS.posCardLe
    have ha : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) := by
      apply one_le_pow₀
      rw [Nat.cast_one, one_div]
      exact (one_le_inv₀ hε0).2 (by linarith [hS.cardDepLe])
    have hb : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ (1 : ℕ) := by
      rw [pow_one]
      have h3 : (1 : ℝ) ≤ κ := by exact_mod_cast hOneStrictBound_3
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      exact one_le_mul_of_one_le_of_one_le h3 h4
    have hc2Impl : (2 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by omega))
    have hab : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) :=
      one_le_mul_of_one_le_of_one_le ha hb
    calc (2 : ℝ) ≤ sc.T ^ c := hc2Impl
      _ ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) * sc.T ^ c :=
          le_mul_of_one_le_left (pow_nonneg hT0Impl.le c) hab
      _ ≤ N := h1
  have hA1 : (1 : ℝ) ≤ (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl := by
    obtain ⟨e0, he0⟩ := depInProof_133.1
    have hb := depInProof_133.2.2 (⟨e0, he0⟩, fun _ => 1) (⟨0, hOneStrictBound_3⟩, 0)
    have hPowEqPowLePowRight_8 : 2 ≤ N := by exact_mod_cast hN2
    haveI : Fact (1 < N) := ⟨by omega⟩
    have hNeInProof : matrixInProof_47 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, hOneStrictBound_3⟩, 0) ≠ 0 := by
      show (N : ℤ) * e0 (⟨0, hOneStrictBound_3⟩, 0) + (((1 : ZMod N).val : ℕ) : ℤ) ≠ 0
      rw [ZMod.val_one]
      intro h0
      have hd : (N : ℤ) ∣ 1 := ⟨-(e0 (⟨0, hOneStrictBound_3⟩, 0)), by push_cast at h0; linear_combination h0⟩
      have := Int.eq_one_of_dvd_one (by positivity) hd
      omega
    have h1 : (1 : ℝ) ≤ |((matrixInProof_47 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, hOneStrictBound_3⟩, 0) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hNeInProof
    linarith
  have hh1Impl : 1 ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) hS.isDedekindDomainNeIsIntegral.hPowLeH
  have hhT : sc.T ≤ h * sc.T := le_mul_of_one_le_left hT0Impl.le hh1Impl
  have hPowIdentity_897 : sc.T ^ 4 ≤ (h * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ hT0Impl.le hhT 4) (pow_le_pow_right₀ (by linarith) (by omega))
  have hPowEqLeTrans_108 : 0 ≤ (h * sc.T) ^ c := le_trans (by positivity) hPowIdentity_897
  have hlo : (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (le_mul_of_one_le_left hPowEqLeTrans_108 hA1) hNLePow_3
  have hΓ : Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc1 : (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) = (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (matrixInProof_2 κ m) := by
      simp [CoeffEvalCondition, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have hE0 : (0 : ℝ) < 𝓔.card := by exact_mod_cast depInProof_133.1.card_pos
    have inlInr : (0 : ℝ) < N := by linarith
    rw [hc1, Real.log_mul hE0.ne' (by positivity), Real.log_pow]
    linarith
  have hU' : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have sinInProof_4 : ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.AtTopMeasureCondition sc Q ((matrixInProof_128 η m i).of_applyInProof h η)) :=
    fun Q _ => hE c hMulLeJ 1 B x w sc h η ε Θ m κ kl hMap N R hS Q
  haveI : Nonempty ↥𝓔 := depInProof_133.1.to_subtype
  obtain ⟨y₀, hy₀⟩ : ∃ y : FamImpl w (matrixInProof_2 κ m → ZMod N), y = push (comapSubmodule (Equiv.prodComm (matrixInProof_2 κ m → ZMod N) ↥𝓔)
      (FamilyOperations.uniqueApplySymmApply _) (distDistBound (5 * m : ℝ≥0) Prod.fst (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R))) := ⟨_, rfl⟩
  have hMatrixGtOfApply : ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α : matrixInProof_2 κ m => (matrixInProof_128 η m α.2).of_applyInProof h η) (FamImpl.smul ((m : ℝ≥0)⁻¹) y₀)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + ResidueFamilyEstimates.oneInProof sc 6 + 2 * ResidueFamilyEstimates.oneInProof sc 1) := by
    intro Q _ hQq negYInProof J
    obtain ⟨e₀, he₀⟩ : ∃ k : ℕ, k = ⌊U / Real.log 2⌋₊ := ⟨_, rfl⟩
    obtain ⟨Q₀, inrInProof_38⟩ : ∃ Q' : ℕ, Q' = 2 ^ e₀ := ⟨_, rfl⟩
    haveI : NeZero Q₀ := ⟨by rw [inrInProof_38]; exact pow_ne_zero _ two_ne_zero⟩
    have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLogEqLogNonneg : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have hU0Impl : 0 ≤ U := le_trans (by positivity) extInProof
    have hLogEqBy_21 : Real.log (Q₀ : ℝ) = e₀ * Real.log 2 := by
      rw [inrInProof_38, Nat.cast_pow, Real.log_pow]
      norm_num
    have hLogIdentity_61 : Real.log (Q₀ : ℝ) ≤ U := by
      rw [hLogEqBy_21]
      have h1 : (e₀ : ℝ) ≤ U / Real.log 2 := by
        rw [he₀]
        exact Nat.floor_le (div_nonneg hU0Impl hl2Impl.le)
      calc (e₀ : ℝ) * Real.log 2 ≤ U / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right h1 hl2Impl.le
        _ = U := div_mul_cancel₀ U hl2Impl.ne'
    have hLogEqBy_319 : U - 1 ≤ Real.log (Q₀ : ℝ) := by
      rw [hLogEqBy_21]
      have h1 : U / Real.log 2 < e₀ + 1 := by
        rw [he₀]
        exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hl2Impl] at h1
      linarith
    have hMulIdentity_147 := negYInProof (⟨0, hOneStrictBound_3⟩, 0)
    have hLogIdentity_133 : 3 * sc.n * Real.log sc.Y ≤ Real.log (Q₀ : ℝ) := by linarith [hMulIdentity_147.1, hMulIdentity_147.2]
    have hPosOfNeZeroIdentity_5 : (0 : ℝ) < Q₀ := by
      rw [inrInProof_38]
      positivity
    have hExpEqExpBound_3 : Real.exp (3 * sc.n * Real.log sc.Y) ≤ Q₀ := PowRpowInvNatCastSetoidTheory.expBound_85 hPosOfNeZeroIdentity_5 hLogIdentity_133
    have hPowEqLeTrans_89 : (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * (h * sc.T) ^ c ≤ Q₀ := le_trans hNLePow_3 hExpEqExpBound_3
    have hPowEqLeTrans_103 : (h * sc.T) ^ c ≤ Q₀ := le_trans hlo hExpEqExpBound_3
    have hLogIdentity_277 : Real.log (Q₀ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have J₀ : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc Q₀ ((matrixInProof_128 η m α.2).of_applyInProof h η) :=
      fun α => Classical.choice (sinInProof_4 Q₀ hPowEqLeTrans_103 hLogIdentity_133 hLogIdentity_277 α.2)
    have H1 := finrankLog_3 Q₀ ⟨e₀, inrInProof_38⟩ hPowEqLeTrans_89 hLogIdentity_133 hLogIdentity_61 J₀
    have hex₀ : ∀ (Q' : ℕ) [NeZero Q'], Q₀ ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        ∀ α : matrixInProof_2 κ m, Nonempty (w.AtTopMeasureCondition sc Q' ((matrixInProof_128 η m α.2).of_applyInProof h η)) := by
      intro Q' _ hQQ' hQQ_3 α
      have h1 : (Q₀ : ℝ) ≤ Q' := by exact_mod_cast hQQ'
      exact sinInProof_4 Q' (le_trans hPowEqLeTrans_103 h1) (le_trans hLogIdentity_133 (Real.log_le_log hPosOfNeZeroIdentity_5 h1)) hQQ_3 α.2
    have ht : ∀ (γ : CoeffEvalCondition 𝓔 N) (α : matrixInProof_2 κ m), (|((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)|) * sc.T ^ 4 ≤ Q₀ := by
      intro γ α
      have hb := depInProof_133.2.2 (γ.1, 0) α
      have hr : matrixInProof_47 𝓔 N (γ.1, 0) α = (N : ℤ) * γ.1.1 α := by simp [matrixInProof_47]
      rw [hr] at hb
      have h1 : |((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)| = |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| := by
        push_cast
        exact abs_neg _
      rw [h1]
      calc |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| * sc.T ^ 4
          ≤ (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ ≤ (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * (h * sc.T) ^ c :=
            mul_le_mul_of_nonneg_left hPowIdentity_897 (by linarith)
        _ ≤ Q₀ := hPowEqLeTrans_89
    have H2 := HQQFinOneEqZeroTheory.zModGt_55 (p := fun α : matrixInProof_2 κ m => (matrixInProof_128 η m α.2).of_applyInProof h η) hTi hσ hΓ Q₀
      (by linarith) (by linarith) hex₀ J₀ (fun (γ : CoeffEvalCondition 𝓔 N) (α : matrixInProof_2 κ m) => -((N : ℤ) * γ.1.1 α)) ht 5
      (by norm_num)
    have hActSmulIdentity := actSmul H2 (m : ℝ≥0)
    have hiff : ∀ a a' : CoeffEvalCondition 𝓔 N, (fun (γ : CoeffEvalCondition 𝓔 N) (α : matrixInProof_2 κ m) => -((N : ℤ) * γ.1.1 α)) a =
        (fun (γ : CoeffEvalCondition 𝓔 N) (α : matrixInProof_2 κ m) => -((N : ℤ) * γ.1.1 α)) a' ↔ a.1 = a'.1 := by
      intro a a'
      have inlInr : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
      constructor
      · intro hh
        apply Subtype.ext
        funext α
        have h1 := congrFun hh α
        simp only [neg_inj] at h1
        exact mul_left_cancel₀ inlInr h1
      · intro hh
        funext α
        simp only [hh]
    have hToNNRealIdentity_12 : distDistBound (5 * m : ℝ≥0) Prod.fst (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) =
        add (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) (ShiftedCoefficientFamilies.famInProof_14 (5 * m : ℝ≥0) (Prod.fst : CoeffEvalCondition 𝓔 N → ↥𝓔)) :=
      YTsubAddCancelOfLeTheory.yIdentity_10 rfl
    have hToNNRealIdentity_14 : distDistBound (5 * m : ℝ≥0) Prod.fst (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) =
        add (FamImpl.smul (m : ℝ≥0) (ShiftedCoefficientFamilies.famInProof_14 (w := w) 5
          (fun (γ : CoeffEvalCondition 𝓔 N) (α : matrixInProof_2 κ m) => -((N : ℤ) * γ.1.1 α)))) (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R) := by
      apply YTsubAddCancelOfLeTheory.yIdentity_10
      funext X
      show (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R).Y X ⊞₂ (5 * m : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (X o).1) =
        (m : ℝ≥0) • ((5 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry
          (fun o => (fun (γ : CoeffEvalCondition 𝓔 N) (α : matrixInProof_2 κ m) => -((N : ℤ) * γ.1.1 α)) (X o))) ⊞₂
          (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R).Y X
      rw [RadialMetricAction.boxMidIdentityEq, smul_smul, mul_comm (m : ℝ≥0) 5]
      congr 2
      exact (PowRpowInvNatCastSetoidTheory.unfoldSetoidGt X _ (Prod.fst : CoeffEvalCondition 𝓔 N → ↥𝓔) hiff).symm
    have h₁ : Le (matrixZMod_14 𝓔 N Q₀) (FamImpl.smul (m : ℝ≥0) (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (distDistBound (5 * m : ℝ≥0) Prod.fst (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R))
        (δ * Real.sqrt (Fintype.card (matrixInProof_2 κ m))) := by
      rw [hToNNRealIdentity_12]
      exact actInProof_6 H1 _
    have h₂ : Le (fun (B : matrixInProof_2 κ m → ZMod Q₀) (γ : CoeffEvalCondition 𝓔 N) α => B α + (((-((N : ℤ) * γ.1.1 α)) : ℤ) : ZMod Q₀))
        (FamImpl.smul (m : ℝ≥0) (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (distDistBound (5 * m : ℝ≥0) Prod.fst (mulNotMemNonunits (w := w) 𝓔 N (toNNRealInProof_12 h) R)) ((m : ℝ≥0) * ResidueFamilyEstimates.oneInProof sc 6) := by
      rw [hToNNRealIdentity_14]
      exact actInProof_6 hActSmulIdentity _
    have h₃ := actGt_4 h₁ h₂
    have h₄ := actGt h₃ (FamilyOperations.uniqueApplySymmApply (Equiv.prodComm (matrixInProof_2 κ m → ZMod N) ↥𝓔))
    have h₅ : Le zMod_2 (FamImpl.smul (m : ℝ≥0) (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) y₀
        (δ * Real.sqrt (Fintype.card (matrixInProof_2 κ m)) + (m : ℝ≥0) * ResidueFamilyEstimates.oneInProof sc 6) := by
      rw [hy₀]
      refine pushInProof_2 (fun a p => ?_) h₄
      funext α
      simp only [matrixZMod_14, matrixInProof_47, zMod_2, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      push_cast
      ring
    have h₆ := actSmul h₅ ((m : ℝ≥0)⁻¹)
    have hm0 : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by have := hS.m_pos; omega)
    have hsmImpl : FamImpl.smul ((m : ℝ≥0)⁻¹) (FamImpl.smul (m : ℝ≥0) (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) =
        FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl := by
      apply YTsubAddCancelOfLeTheory.yIdentity_10
      funext X
      show (m : ℝ≥0)⁻¹ • (m : ℝ≥0) • _ = _
      rw [smul_smul, inv_mul_cancel₀ hm0, one_smul]
    rw [hsmImpl] at h₆
    have h₇ : Le zMod_2 (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (FamImpl.smul ((m : ℝ≥0)⁻¹) y₀)
        ((δ + ResidueFamilyEstimates.oneInProof sc 6) * Real.sqrt (Fintype.card (matrixInProof_2 κ m))) := by
      refine actInProof h₆ ?_
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      have hCastNeZeroDistinct : (m : ℝ) ≠ 0 := by positivity
      have hValueNonneg_40 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := Real.rpow_nonneg hT0Impl.le _
      have hs0 : 0 ≤ Real.sqrt (Fintype.card (matrixInProof_2 κ m)) := Real.sqrt_nonneg _
      have hmi : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
      have hCoeffNeMemSupportIff : 0 ≤ (m : ℝ)⁻¹ := by positivity
      have hds : 0 ≤ δ * Real.sqrt (Fintype.card (matrixInProof_2 κ m)) := mul_nonneg hδ hs0
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      calc (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (matrixInProof_2 κ m)) + m * ResidueFamilyEstimates.oneInProof sc 6)
          = (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (matrixInProof_2 κ m))) + ResidueFamilyEstimates.oneInProof sc 6 := by
            rw [mul_add, ← mul_assoc (m : ℝ)⁻¹ (m : ℝ), inv_mul_cancel₀ hCastNeZeroDistinct, one_mul]
        _ ≤ δ * Real.sqrt (Fintype.card (matrixInProof_2 κ m)) + ResidueFamilyEstimates.oneInProof sc 6 * Real.sqrt (Fintype.card (matrixInProof_2 κ m)) := by
            have h1 := mul_le_of_le_one_left hds hmi
            have h2 := le_mul_of_one_le_right hValueNonneg_40 hM1
            linarith
        _ = (δ + ResidueFamilyEstimates.oneInProof sc 6) * Real.sqrt (Fintype.card (matrixInProof_2 κ m)) := by ring
    have hq4 : ∀ α : matrixInProof_2 κ m, ((fun _ : matrixInProof_2 κ m => N) α : ℝ) * sc.T ^ 4 ≤ Q α := by
      intro α
      have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      exact le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (hQq α)
    have hleInProof : ∀ α : matrixInProof_2 κ m, (Q α : ℝ) * sc.T ^ 4 ≤ ((fun _ : matrixInProof_2 κ m => Q₀) α : ℝ) := by
      intro α
      have hValueEqZero_29 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hpos : (0 : ℝ) < Q α * sc.T ^ 4 := by positivity
      show (Q α : ℝ) * sc.T ^ 4 ≤ Q₀
      rw [← Real.log_le_log_iff hpos hPosOfNeZeroIdentity_5, Real.log_mul hValueEqZero_29.ne' (by positivity), Real.log_pow]
      have := (negYInProof α).2
      push_cast
      linarith
    exact ResidueFamilyEstimates.actInProof_5 (Q₀ := fun _ : matrixInProof_2 κ m => Q₀) (Q := Q) hTi hσ (FamImpl.smul ((m : ℝ≥0)⁻¹) y₀)
      (fun _ => hLogIdentity_277) J₀ h₇ hq4 hleInProof J
  have hA2 := ResidueFamilyEstimates.famGt_4 hTi hσ hU' ((5 : ℝ≥0)⁻¹) (FamImpl.smul ((m : ℝ≥0)⁻¹) y₀)
    (fun Q _ _ negYInProof α => by
      have hAevalGtElim : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      exact sinInProof_4 (Q α) (le_trans hlo (PowRpowInvNatCastSetoidTheory.expBound_85 hAevalGtElim (negYInProof α).1)) (negYInProof α).1
        (le_trans (negYInProof α).2 hU') α.2) hMatrixGtOfApply
  have hp : (fun α : matrixInProof_2 κ m => (5 : ℝ≥0)⁻¹ • (matrixInProof_128 η m α.2).of_applyInProof h η) =
      fun α => (matrixInProof_230 η m α.2).of_applyInProof h η := by
    funext α j μ
    simp only [Pi.smul_apply, smul_eq_mul, MatrixInProof.of_applyInProof, matrixInProof_230]
    split_ifs <;> simp [div_eq_inv_mul]
  have hy : FamImpl.smul ((5 : ℝ≥0)⁻¹) (FamImpl.smul ((m : ℝ≥0)⁻¹) y₀) = famMatrix (w := w) 𝓔 N (toNNRealInProof_12 h) R := by
    apply YTsubAddCancelOfLeTheory.yIdentity_10
    funext X
    rw [hy₀]
    show (5 : ℝ≥0)⁻¹ • (m : ℝ≥0)⁻¹ • _ = ((5 * m : ℝ≥0))⁻¹ • _
    rw [smul_smul, mul_inv]
  rw [hp, hy] at hA2
  unfold ResidueFamilyEstimates.AlgebraMapCondition_2 at hA2 ⊢
  intro Q _ hQq negYInProof J
  refine actInProof (hA2 Q hQq negYInProof J) ?_
  have hs0 : 0 ≤ Real.sqrt (Fintype.card (matrixInProof_2 κ m)) := Real.sqrt_nonneg _
  apply mul_le_mul_of_nonneg_right _ hs0
  simp only [NNReal.coe_inv, NNReal.coe_ofNat, Nat.cast_one, one_mul]
  linarith

end ArtinLSeries.Base.MPosBaseTheory
