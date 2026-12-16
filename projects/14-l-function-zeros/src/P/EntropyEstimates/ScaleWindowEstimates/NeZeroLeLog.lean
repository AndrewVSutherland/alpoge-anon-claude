module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroLeLog2
public import P.GaloisPrimeEstimates.ScaleParameters.CardLeMatrix
public import P.LogMeasureWeights.InterlacedWeightRecursion.ConeZMod
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.RLeRpowNegOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem neZeroLeLog_11 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, qInProof * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q α.2) (icoIndicator_2 g i₀ kl hMap α),
    ∀ (B' : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q) (X : MixedSampleSpace → CoeffEvalCondition 𝓔 N), IsUniformLocal (pairVariables B' X) →
      |conePairing ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (B' o) (X o)))
        (entropyFiltration w.A.toGaussianGeometry B')| ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  obtain ⟨C₀, c₀, hF⟩ := ArtinLSeries.Filter.PowLeOfLeOneInvAntiTheory.neZeroLeLog_5 hH 1
  refine ⟨C₀, max c₀ 4, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 Q _ hQ hLogLePow_11 J B' X hBX
  have hupImpl := hF C₀ (max c₀ 4) le_rfl (le_max_left _ _) w sc g hE ε Θ r κ m N ϖ i₀ kl hMap hS 𝓔 hinj qInProof
    matrixInProof_955 hLogLePow_15 Q hQ hLogLePow_11 J B' X hBX
  clear hF
  obtain ⟨hPowEqBy, -, hE2Nonneg⟩ := hE.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hPowEqBy
  have hLeTransIdentity_100 : (400 : ℝ) ≤ sc.T := le_trans ((by norm_num : (400 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hPowEqBy
  clear hPowEqBy
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one coefficientNormInProof
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.leTransLe
  have hPowEqPowPos_2 : Θ ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ hOneStrictBound_2 (le_max_right c₀ 4)) hS.hPowBound_7
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    have hm : ((m : ℝ) + 1) ≤ 2 * Θ := by
      have : (m : ℝ) ≤ r := by exact_mod_cast hS.hMLeR
      linarith [hS.r_le]
    have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith [hS.realInProof_6]
  have fullCondition : sc.T⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hLogBound_50 : conePairing ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => zMod_19 1 (B' o) (X o)))
      (entropyFiltration w.A.toGaussianGeometry B') ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    refine hupImpl.trans (le_trans (le_of_eq ?_) fullCondition)
    simp
  have hAdd : IsUniformLocal (fun o => zMod_19 1 (B' o) (X o)) := hBX.comp zModToFun
  have hHyx_2 : ∀ α : matrixInProof_2 κ m, IsUniformLocal (fun o => zMod_19 1 (B' o) (X o) α) := by
    intro α
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun α : matrixInProof_2 κ m => ZMod (Q α.2)) α) :=
      Function.surjective_eval α
    exact hAdd.comp (cardEqFintypeCardCardSubtype _ hs)
  have hB : IsUniformLocal B' := hBX.comp (ZeroFreeHalfPlane.CastEqValMeasurableZeroTheory.cardCardCongrGt (Equiv.refl _))
  have independentInProof_2 : H B' ≤ sc.T := by
    rw [hB.H, Fintype.card_pi]
    simp only [ZMod.card, Nat.cast_prod]
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have h1 : ∀ α : matrixInProof_2 κ m, Real.log (Q α.2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) / 2 := fun α =>
      (hLogLePow_11 α.2).trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)) (by norm_num))
    calc ∑ α, Real.log (Q α.2 : ℝ) ≤ ∑ _α : matrixInProof_2 κ m, sc.T ^ (1 / 2 : ℝ) / 2 := Finset.sum_le_sum fun α _ => h1 α
      _ = (Fintype.card (matrixInProof_2 κ m) : ℝ) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 * Θ ^ 2) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        gcongr
      _ ≤ sc.T := by
        have hs : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
          rw [← Real.rpow_add hT0Impl]; norm_num
        have hSBound_11 : Θ ^ 2 ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          apply Real.le_sqrt_of_sq_le
          nlinarith
        have hp : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT0Impl.le _
        nlinarith
  have hlowImpl := w.cardLeMatrix_3 J (fun α o => zMod_19 1 (B' o) (X o) α) hHyx_2 B' hB.1 independentInProof_2
  have finsuppSingle_53 : 100 * (Fintype.card (matrixInProof_2 κ m) : ℝ) * sc.e * sc.T ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    refine le_trans ?_ fullCondition
    have he0 : 0 ≤ sc.e := sc.valuePos.le
    have hTe : sc.e * sc.T ^ 20 ≤ 1 := by
      have memComplSingletonIff : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg hT0Impl.le]; norm_cast
      have hp : 0 < sc.T ^ 20 := by positivity
      have := mul_le_mul_of_nonneg_right (hE2Nonneg.trans_eq memComplSingletonIff) hp.le
      rwa [inv_mul_cancel₀ hp.ne'] at this
    have hPowEqLeTrans_4 : 200 * sc.T ^ 3 ≤ sc.T ^ 20 := by
      have h1 : sc.T ^ 3 * 200 ≤ sc.T ^ 3 * sc.T := by
        have : (0 : ℝ) ≤ sc.T ^ 3 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
      have h2 : sc.T ^ 4 ≤ sc.T ^ 20 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      nlinarith [h1, h2]
    have hTBound_3 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)) hPowEqPowPos_2
    have hc : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ 2 * sc.T := hcard.trans (by linarith)
    have key : 100 * (Fintype.card (matrixInProof_2 κ m) : ℝ) * sc.e * sc.T * sc.T ≤ 1 := by
      have hc0 : (0 : ℝ) ≤ Fintype.card (matrixInProof_2 κ m) := Nat.cast_nonneg _
      calc 100 * (Fintype.card (matrixInProof_2 κ m) : ℝ) * sc.e * sc.T * sc.T
          ≤ 100 * (2 * sc.T) * sc.e * sc.T * sc.T := by gcongr
        _ = sc.e * (200 * sc.T ^ 3) := by ring
        _ ≤ sc.e * sc.T ^ 20 := mul_le_mul_of_nonneg_left hPowEqLeTrans_4 he0
        _ ≤ 1 := hTe
    calc 100 * (Fintype.card (matrixInProof_2 κ m) : ℝ) * sc.e * sc.T
        = (100 * (Fintype.card (matrixInProof_2 κ m) : ℝ) * sc.e * sc.T * sc.T) * sc.T⁻¹ := by
          field_simp
      _ ≤ 1 * sc.T⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hT0Impl.le)
      _ = sc.T⁻¹ := one_mul _
  rw [abs_le]
  refine ⟨?_, hLogBound_50⟩
  have : -(ResidueFamilyEstimates.oneInProof sc 5) ≤ -(100 * (Fintype.card (matrixInProof_2 κ m) : ℝ) * sc.e * sc.T) := neg_le_neg finsuppSingle_53
  exact this.trans hlowImpl

end ArtinLSeries.Filter.RLeRpowNegOneTheory
