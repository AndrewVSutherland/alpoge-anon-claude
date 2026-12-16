module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.SupportIdentity
public import P.GaloisReductionEstimates.RationalBoxSums.UnivCardLeMatrix
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsNeZeroMatrix2
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
public import P.EntropyEstimates.ScaleWindowEstimates.Matrix
public import P.ResidueBoxFamilies.FamilyOperations.Restrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.LeOfPowLePowLeftRpowLeRpowTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

set_option maxHeartbeats 800000 in
theorem small (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      ∀ (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N) (D : MixedSampleSpace → (matrixInProof_2 κ m → ZMod N₁)), IsUniformLocal (fun o => (X o, D o)) →
        dist ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X)
          ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y fun o => zMod_15 (X o) (D o)) ≤
          ResidueFamilyEstimates.oneInProof sc 3) →
      FamilyOperations.submoduleInProof_46 (FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  obtain ⟨C₁, c₁, hO⟩ := OneLeRpowHQTheory.supportIdentity hH
  obtain ⟨C₃, c₃, hMatrixBound_9⟩ := PowRpowInvNatCastRLeTheory.existsNeZeroMatrix_9
  refine ⟨C₁ + C₃ + 1, c₁ + c₃ + 20, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15 Q _ hQ1Impl hQ2Impl J hyp
  classical
  have h10Impl : (10 : ℝ) ≤ 10 ^ (5000 : ℕ) := le_self_pow₀ (by norm_num) (by norm_num)
  have hEquivIdentity_4 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) (h10Impl.trans hE.subfieldIdentity_2.1)
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg hT0Impl.le _
  by_cases hX : ∃ X : MixedSampleSpace → CoeffEvalCondition 𝓔 N, IsUniformLocal X
  swap
  · simp only [FamilyOperations.submoduleInProof_46, dif_neg hX]
    exact hExpIdentity_6
  obtain ⟨X₀, hValuationIdentity_3⟩ := hX
  have hValueNonneg_48 : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) / ε := by
    have hcomapImpl : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    rw [le_div_iff₀ hS.ε_pos]
    linarith [hS.cardDepLe]
  have hExpBound_10 : 0 < sc.T ^ 10 := pow_pos hT0Impl 10
  have cardInProof_125 : 2 * sc.T ^ 10 ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (((C₁ + C₃ + 1 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ hValueNonneg_48
    have h2 : sc.T ^ 11 ≤ sc.T ^ (c₁ + c₃ + 20) := pow_le_pow_right₀ coefficientNormInProof (by omega)
    have h3 : 2 * sc.T ^ 10 ≤ sc.T ^ 11 := by
      rw [pow_succ]
      nlinarith
    have h4 := hS.posCardLe
    have h5 := mul_le_mul_of_nonneg_right h1 (pow_pos hT0Impl (c₁ + c₃ + 20)).le
    linarith
  obtain ⟨N₁, hRpowNonneg_4⟩ : ∃ n : ℕ, n = ⌊(N : ℝ) / sc.T ^ 10⌋₊ := ⟨_, rfl⟩
  have hq : (2 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ hExpBound_10]
    linarith
  have hOneLeIffNeZeroIdentity_5 : 1 ≤ N₁ := by
    rw [hRpowNonneg_4]
    exact Nat.le_floor (by push_cast; linarith)
  haveI : NeZero N₁ := ⟨by omega⟩
  have hPowEqBy_652 : (N₁ : ℝ) * sc.T ^ 10 ≤ N := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 by positivity)
    rw [← hRpowNonneg_4, le_div_iff₀ hExpBound_10] at h
    exact h
  have hPowEqBy_368 : (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 := by
    have h1 := Nat.lt_floor_add_one ((N : ℝ) / sc.T ^ 10)
    rw [← hRpowNonneg_4] at h1
    have h2 : (1 : ℝ) ≤ N₁ := by exact_mod_cast hOneLeIffNeZeroIdentity_5
    have h3 : (N : ℝ) / sc.T ^ 10 ≤ 2 * N₁ := by linarith
    rw [div_le_iff₀ hExpBound_10] at h3
    linarith
  obtain ⟨D, hValuationEqOne, hDi⟩ := isRatLeSqrt (matrixInProof_2 κ m → ZMod N₁) hValuationIdentity_3.1
  have hXD : IsUniformLocal (fun o => (X₀ o, D o)) := indepIff.2 ⟨hValuationIdentity_3, hValuationEqOne, hDi.symm⟩
  have hf : Function.Bijective (fun p : CoeffEvalCondition 𝓔 N × (matrixInProof_2 κ m → ZMod N₁) => (zMod_15 p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext ((MeasureTheoryRpowLeRpowTheory.PiSplitAtSymmApplyToNatAddToNatNegTheory.submoduleGt_16 𝓔 d).1 h1) rfl
    · rintro ⟨z, d⟩
      obtain ⟨x, hx⟩ := (MeasureTheoryRpowLeRpowTheory.PiSplitAtSymmApplyToNatAddToNatNegTheory.submoduleGt_16 𝓔 d).2 z
      exact ⟨(x, d), Prod.ext hx rfl⟩
  have hXLeExp : IsUniformLocal (fun o => zMod_15 (X₀ o) (D o)) :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E := (fun o => zMod_15 (X₀ o) (D o))) (E' := D) (IsUniformLocal.comp hXD (cardOfBijectiveCardCongrGt hf))
  have hDistGtUnivCard : dist ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X₀) ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) ≤ ResidueFamilyEstimates.oneInProof sc 3 := hyp N₁ hPowEqBy_652 X₀ D hXD
  have hu0 : ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X₀).firstMoment = 0 := (FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).mean X₀ hValuationIdentity_3
  have hSubmoduleMatrixEqFix_2 : IsFixedByStabilizer X₀ ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X₀) := (FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).fix X₀ hValuationIdentity_3
  have hYIdentity_2 : conePairing ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_15 (X₀ o) (D o))) ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X₀) ≤ ResidueFamilyEstimates.oneInProof sc 4 * radius ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X₀) :=
    hO w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) 𝓔 hinj qInProof hToRingEquivEqBy hLogLePow_15
      Q (fun i => powLeQ_2 sc (Nat.cast_nonneg _) (by omega) (hQ1Impl i)) hQ2Impl J N₁ hPowEqBy_652 hPowEqBy_368 X₀ D hXD _ hu0 hSubmoduleMatrixEqFix_2
  have hnx : radius ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_15 (X₀ o) (D o))) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hMatrixBound_9 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl hMap (hS.mono (by omega) (by omega)) 𝓔 Q hQ2Impl J _ hXLeExp
  have hsq : radius ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) ^ 2 ≤ conePairing ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_15 (X₀ o) (D o))) ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) := CardNeZeroArbitraryTheory.univCardLeMatrix (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) _ hXLeExp
  have hnuImpl : radius ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X₀) = radius ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) := by
    rw [← FamilyOperations.submoduleIdentity_5 (FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) X₀ hValuationIdentity_3, ← FamilyOperations.submoduleIdentity_5 (FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (fun o => zMod_15 (X₀ o) (D o)) hXLeExp]
  rw [FamilyOperations.submoduleIdentity_5 (FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (fun o => zMod_15 (X₀ o) (D o)) hXLeExp]
  have hv0Impl : 0 ≤ radius ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) := dist_nonneg
  have hx0 : 0 ≤ radius ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_15 (X₀ o) (D o))) := dist_nonneg
  have hSqrtBound_5 : conePairing ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_15 (X₀ o) (D o))) ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) ≤ radius ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_15 (X₀ o) (D o))) * radius ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) := (abs_le.1 (matrixLeMul _ _)).2
  have hvx : radius ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) ≤ radius ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_15 (X₀ o) (D o))) := by
    rcases eq_or_lt_of_le hv0Impl with h | h
    · rw [← h]
      exact hx0
    · exact le_of_mul_le_mul_right (by nlinarith [hsq, hSqrtBound_5]) h
  have hsub := (abs_le.1 (matrixLeDist_2 ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_15 (X₀ o) (D o))) ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X₀))).2
  have hdist : dist ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X₀) ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
    rw [dist_comm]
    exact hDistGtUnivCard
  have hmainImpl : radius ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) ^ 2 ≤ ResidueFamilyEstimates.oneInProof sc 4 * radius ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) + radius ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_15 (X₀ o) (D o))) * ResidueFamilyEstimates.oneInProof sc 3 := by
    have h1 := mul_le_mul_of_nonneg_left hdist hx0
    rw [hnuImpl] at hYIdentity_2
    linarith
  have hExpIdentity_2 : ResidueFamilyEstimates.oneInProof sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by
    unfold ResidueFamilyEstimates.oneInProof
    norm_num
  have hBijectiveKerEqSpanEq : ResidueFamilyEstimates.oneInProof sc 4 = sc.T ^ (-(1 / 81 : ℝ)) := by
    unfold ResidueFamilyEstimates.oneInProof
    norm_num
  have hLe_119 : ResidueFamilyEstimates.oneInProof sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold ResidueFamilyEstimates.oneInProof
    norm_num
  have ltTransPolynomialIdentityLt : ResidueFamilyEstimates.oneInProof sc 3 ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
    rw [hExpIdentity_2, hBijectiveKerEqSpanEq]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hValueNonneg_153 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 3 := Real.rpow_nonneg hT0Impl.le _
  have hRpowNonnegIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 4 := Real.rpow_nonneg hT0Impl.le _
  have ncardInProof_5 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
  have hb : radius ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) ^ 2 ≤ 2 * ResidueFamilyEstimates.oneInProof sc 4 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : ResidueFamilyEstimates.oneInProof sc 4 * radius ((FamilyOperations.univCard 1 (arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_15 (X₀ o) (D o))) ≤ ResidueFamilyEstimates.oneInProof sc 4 * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left (hvx.trans hnx) hRpowNonnegIdentity_6
    have h2 : radius ((arithmeticSearchHeights (N := N) 𝓔 fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_15 (X₀ o) (D o))) * ResidueFamilyEstimates.oneInProof sc 3 ≤ sc.T ^ (1 / 1000 : ℝ) * ResidueFamilyEstimates.oneInProof sc 4 :=
      mul_le_mul hnx ltTransPolynomialIdentityLt hValueNonneg_153 ncardInProof_5
    linarith
  have hkeyImpl : 2 * ResidueFamilyEstimates.oneInProof sc 4 * sc.T ^ (1 / 1000 : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 5 ^ 2 := by
    rw [hBijectiveKerEqSpanEq, hLe_119]
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
        calc (2 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ sc.T := hE.subfieldIdentity_2.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    have hA : sc.T ^ (-(1 / 81 : ℝ)) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) :=
      (Real.rpow_add hT0Impl _ _).symm
    have hB : (sc.T ^ (-(1 / 243 : ℝ))) ^ 2 =
        sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) * sc.T ^ (1 / 243 - 1 / 1000 : ℝ) := by
      rw [← Real.rpow_add hT0Impl, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
      norm_num
    have hC : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 243 - 1 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hpos : 0 ≤ sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) := Real.rpow_nonneg hT0Impl.le _
    rw [hB, mul_assoc, hA]
    linarith [mul_le_mul_of_nonneg_left (h2.trans hC) hpos]
  exact le_of_pow_le_pow_left₀ two_ne_zero hExpIdentity_6 (hb.trans hkeyImpl)

end ArtinLSeries.Filter.LeOfPowLePowLeftRpowLeRpowTheory
