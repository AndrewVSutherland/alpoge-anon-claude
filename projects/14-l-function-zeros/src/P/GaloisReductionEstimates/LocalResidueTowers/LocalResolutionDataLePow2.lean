module

public import P.GaloisReductionEstimates.LocalResidueTowers.TopLeToNNReal
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow3
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixBound
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SqrtBound
public import P.ResidueGeometry.ResidueFamilies.CompletionIdentity
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem addIdentity_739 (E : LocalResolutionData L) (F : E.LocalLogConditionRLeTopLeData) (o : MixedSampleSpace) :
    E.w.submoduleInProof_5 1 (F.X.X 0) o = 1 * E.w.submoduleInProof_5 1 F.X.submoduleExpIdentity_2 o + (F.S.Ω : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) (F.X.V o) := by
  have hvalImpl : ∀ c, (((F.X.X 0 o c).val : ℕ) : ℤ) =
      (F.S.Ω : ℤ) * ((F.X.V o c).val : ℤ) + ((F.X.submoduleExpIdentity_2 o c).val : ℤ) := by
    intro c
    have hPrimrecSuccEqZero_3 : (F.X.submoduleExpIdentity_2 o c).val < F.S.Ω := ZMod.val_lt _
    have hV : (F.X.V o c).val < F.S.cardOnePoint := ZMod.val_lt _
    have hlt : F.S.Ω * (F.X.V o c).val + (F.X.submoduleExpIdentity_2 o c).val < F.S.N 0 := by
      rw [LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3.mulIdentity_95]
      nlinarith
    have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.submoduleExpIdentity_2 o c).val : ℕ) : ZMod (F.S.N 0)) := by
      simp [LocalImpl.ZeroEmodSubEmodTheory.RedData.X, LocalImpl.ZeroEmodSubEmodTheory.RedData.posOfNeZero, LocalImpl.ZeroEmodSubEmodTheory.RedData.T,
        LocalImpl.ZeroEmodSubEmodTheory.mulEqSubmonoid]
    rw [hX, ZMod.val_natCast_of_lt hlt]
    push_cast
    ring
  show (∑ c, (((F.X.X 0 o c).val : ℕ) : ℤ) • E.w.linearIndependentMemSubmodule 1 c) =
    1 * (∑ c, (((F.X.submoduleExpIdentity_2 o c).val : ℕ) : ℤ) • E.w.linearIndependentMemSubmodule 1 c) +
      (F.S.Ω : 𝓞 L) * ∑ c, (((F.X.V o c).val : ℕ) : ℤ) • E.w.linearIndependentMemSubmodule 1 c
  rw [one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hvalImpl c]
  simp only [add_smul, mul_smul, zsmul_eq_mul, Int.cast_natCast]
  ring

theorem localResolutionDataLePow (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b (F.B ⊞₂ entropyFiltration E.w.W F.X.V) (E.S.isUnitIffEval F.univErase_2) ≤
        E.S.b (F.EffectiveFormInjectiveCondition ⊞₂ entropyFiltration E.w.W F.X.V) (E.S.isUnitIffEval F.univErase_2) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, k + 5, fun E hE F _ => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZ1
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hByIdentity_52 : IsUniformLocal (pairVariables F.X.submoduleExpIdentity_2 F.X.V) := by
    let f : expIdentity E.w.D F.S.Ω × expIdentity E.w.D F.S.cardOnePoint × ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) →+ expIdentity E.w.D F.S.Ω × expIdentity E.w.D F.S.cardOnePoint :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact IsUniformLocal.comp F.X.valuationIdentity_2 (cardEqFintypeCardCardSubtype f hf)
  have hPrimrecSuccEqZero_3 : IsUniformLocal F.X.submoduleExpIdentity_2 := (indepIff.mp hByIdentity_52).1
  have hV : IsUniformLocal F.X.V := (indepIff.mp hByIdentity_52).2.1
  have hClosedBallMembership : IsUniformLocal (F.X.X 0) := by
    have h := F.X.matrixZModZModGt 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → expIdentity E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) →+
        expIdentity E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => expIdentity E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact IsUniformLocal.comp h (cardEqFintypeCardCardSubtype g hg)
  have hAdm0 := F.topBound_2.2.2.2.2
  have hAddMonoidHom := F.topLe_3.2.2.2.2
  have hCardEqBy_86 : (Fintype.card E.w.D : ℝ) * Real.log F.S.cardOnePoint ≤ E.sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hAdm0.2
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
    rw [LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3.mulIdentity_95]
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
  have hHV : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    nlinarith
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hcR
  have initInProof_2 : ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (E.coneAckMembershipNe F.v) :=
    ⟨F.topBound_2.1, F.topBound_2.2.1, E.g, E.logBound, E.hMulLeB, F.topBound_2.2.2.2.1⟩
  have hpr : eventProbability (fun o => E.w.submoduleInProof_5 1 (F.X.X 0) o ≠
      1 * E.w.submoduleInProof_5 1 F.X.submoduleExpIdentity_2 o + (F.S.Ω : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) (F.X.V o)) ≤ E.sc.τ / 8 := by
    have h0 : (fun o => E.w.submoduleInProof_5 1 (F.X.X 0) o ≠
        1 * E.w.submoduleInProof_5 1 F.X.submoduleExpIdentity_2 o + (F.S.Ω : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) (F.X.V o)) = fun _ => False :=
      funext fun o => by rw [addIdentity_739 E F o]; simp
    rw [h0]
    have hp0 : eventProbability (fun _ : MixedSampleSpace => False) = 0 := by simp [eventProbability]
    rw [hp0]
    exact div_nonneg E.sc.valuePos_2.le (by norm_num)
  have hd : dist (F.B ⊞₂ entropyFiltration E.w.W F.X.V) (F.EffectiveFormInjectiveCondition ⊞₂ entropyFiltration E.w.W F.X.V) ≤ E.sc.e * E.sc.T ^ 2 :=
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLeMul_9 E.ℛ hc1 initInProof_2 hAddMonoidHom hAdm0 hByIdentity_52 hClosedBallMembership hHV 1 (Or.inl rfl)
      (fun v => (F.S.Ω : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) v) hpr
  have hvol : E.S.surjectiveIffValuation.integralIdentity (E.S.surjectiveIffValuation.isUnitIffEval F.univErase_2) = 0 := (E.S.surjectiveIffValuation.integralIdentityIdentity F.univErase_2 F.univErase_2).2.1
  have hlip := (E.S.surjectiveIffValuation.integralIdentityIdentity (F.B ⊞₂ entropyFiltration E.w.W F.X.V) (F.EffectiveFormInjectiveCondition ⊞₂ entropyFiltration E.w.W F.X.V)).2.2.2.2
    (E.S.surjectiveIffValuation.isUnitIffEval F.univErase_2) L2Point.o hvol E.S.surjectiveIffValuation.integralIdentityEqZero
  rw [E.S.surjectiveIffValuation.valueEqZero_16, E.S.surjectiveIffValuation.valueEqZero_16, sub_self, sub_zero] at hlip
  have hno : dist (E.S.surjectiveIffValuation.isUnitIffEval F.univErase_2) L2Point.o ≤ radius F.univErase_2 := by
    have h1 := (E.S.surjectiveIffValuation.integralIdentityIdentity F.univErase_2 0).1
    rw [E.S.surjectiveIffValuation.integralIdentityEq] at h1
    exact h1.trans (L2Filtration.distBound_2 E.S.surjectiveIffValuation.totalRank_eq_one _ _)
  have hctr := L2Filtration.distBound_2 E.S.surjectiveIffValuation.totalRank_eq_one (F.B ⊞₂ entropyFiltration E.w.W F.X.V) (F.EffectiveFormInjectiveCondition ⊞₂ entropyFiltration E.w.W F.X.V)
  have key : E.S.surjectiveIffValuation.b (F.B ⊞₂ entropyFiltration E.w.W F.X.V) (E.S.surjectiveIffValuation.isUnitIffEval F.univErase_2) -
      E.S.surjectiveIffValuation.b (F.EffectiveFormInjectiveCondition ⊞₂ entropyFiltration E.w.W F.X.V) (E.S.surjectiveIffValuation.isUnitIffEval F.univErase_2) ≤
      dist (F.B ⊞₂ entropyFiltration E.w.W F.X.V) (F.EffectiveFormInjectiveCondition ⊞₂ entropyFiltration E.w.W F.X.V) * radius F.univErase_2 :=
    (le_abs_self _).trans (hlip.trans (mul_le_mul hctr hno dist_nonneg (dist_nonneg.trans hctr)))
  have algebraMapInProof_146 : 0 ≤ F.σ 0 := by
    have h := F.antitoneInProof (Nat.zero_le F.r)
    rw [F.hEqInProof_4 F.r le_rfl] at h
    exact h
  have logHeightInProof_10 : ∀ j, radius (entropyFiltration E.w.W (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2)) ≤ √E.sc.T := fun j =>
    ZeroFreeHalfPlane.Field.QuantitativeImpl.CardEqNatCardCardAutEqFinrankTheory.sqrtBound_7 E.w hPrimrecSuccEqZero_3
      (fun x => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ (j + 1)) (lieLeNorm (E.w.linearIndependentMemSubmodule 1) x)) hAddMonoidHom.2
  have hPi : radius (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2) ≤ F.σ 0 * √E.sc.T := by
    unfold LocalResolutionData.icoInProof
    refine (ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CardCoeSetEqSumMapToListTheory.spanLeSum _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.hEqInProof_4 F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, radius ((F.σ j - F.σ (j + 1)).toNNReal • entropyFiltration E.w.W (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * √E.sc.T := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.antitoneInProof (Nat.le_succ j))
          rw [RadialMetricAction.valuationIdentity_3, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (logHeightInProof_10 j) hdj
      _ = F.σ 0 * √E.sc.T := by rw [← Finset.sum_mul, hsum]
  have hsq : √E.sc.T ≤ E.sc.T := by
    calc √E.sc.T ≤ √(E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq hT0Impl.le
  have hNodeBound : radius F.univErase_2 ≤ 2 * (E.g.β * E.Z) * E.sc.T := by
    have hVn : radius (entropyFiltration E.w.W F.X.V) ≤ √E.sc.T := ZeroFreeHalfPlane.Field.QuantitativeImpl.CardEqNatCardCardAutEqFinrankTheory.sqrtBound_7 E.w hV id hCardEqBy_86
    have h1 : radius F.univErase_2 ≤ radius (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2) + radius ((F.σ 0).toNNReal • entropyFiltration E.w.W F.X.V) :=
      ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData.spanLeCard (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2) ((F.σ 0).toNNReal • entropyFiltration E.w.W F.X.V)
    rw [RadialMetricAction.valuationIdentity_3, Real.coe_toNNReal _ algebraMapInProof_146] at h1
    have hRootDistinct := F.hMulBound 0
    have hsTImpl := Real.sqrt_nonneg E.sc.T
    nlinarith [mul_le_mul_of_nonneg_left hVn algebraMapInProof_146, mul_le_mul_of_nonneg_right hRootDistinct hsTImpl,
      mul_le_mul_of_nonneg_left hsq (mul_nonneg filterInProof_54.le hZ0.le)]
  have he : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
    le_trans E.logBound.1.1.1 (inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hcR))
  have hEBound : E.sc.e * E.sc.T ^ (k + 5) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right he (pow_nonneg hT0Impl.le (k + 5))
    rwa [inv_mul_cancel₀ (pow_pos hT0Impl _).ne'] at h
  have he0 : 0 ≤ E.sc.e := E.sc.valuePos.le
  have hPowEqPowPos_16 : 0 < E.Z ^ k := pow_pos hZ0 k
  have hInfinitePlaceEqOneLePow : E.Z ^ k * E.Z ≤ E.sc.T := by
    calc E.Z ^ k * E.Z = E.Z ^ (k + 1) := (pow_succ _ _).symm
      _ ≤ E.Z ^ (k + 5) := pow_le_pow_right₀ hZ1 (by omega)
      _ ≤ E.sc.T := hZT
  have coefficientNormInProof_3 : 2 * E.sc.T ^ 4 ≤ E.sc.T ^ (k + 5) := by
    calc 2 * E.sc.T ^ 4 ≤ E.sc.T * E.sc.T ^ 4 := by nlinarith [pow_pos hT0Impl 4, E.sc.tEqLeSelfPowLe]
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ (k + 5) := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hprodImpl : dist (F.B ⊞₂ entropyFiltration E.w.W F.X.V) (F.EffectiveFormInjectiveCondition ⊞₂ entropyFiltration E.w.W F.X.V) * radius F.univErase_2 ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    have h1 : dist (F.B ⊞₂ entropyFiltration E.w.W F.X.V) (F.EffectiveFormInjectiveCondition ⊞₂ entropyFiltration E.w.W F.X.V) * radius F.univErase_2 ≤
        (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) :=
      mul_le_mul hd hNodeBound (valueNonneg _) (mul_nonneg he0 (sq_nonneg _))
    have h3 : 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 1 := by
      calc 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 2 * E.sc.T ^ 3 * E.sc.e * E.sc.T :=
            mul_le_mul_of_nonneg_left hInfinitePlaceEqOneLePow (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hT0Impl.le 3)) he0)
        _ = E.sc.e * (2 * E.sc.T ^ 4) := by ring
        _ ≤ E.sc.e * E.sc.T ^ (k + 5) := mul_le_mul_of_nonneg_left coefficientNormInProof_3 he0
        _ ≤ 1 := hEBound
    have h2 : (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k ≤ E.g.β := by
      calc (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k
          = E.g.β * (2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z)) := by ring
        _ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left h3 filterInProof_54.le
        _ = E.g.β := mul_one _
    rw [← div_eq_mul_inv, le_div_iff₀ hPowEqPowPos_16]
    exact (mul_le_mul_of_nonneg_right h1 hPowEqPowPos_16.le).trans h2
  show E.S.surjectiveIffValuation.b (F.B ⊞₂ entropyFiltration E.w.W F.X.V) (E.S.surjectiveIffValuation.isUnitIffEval F.univErase_2) ≤
    E.S.surjectiveIffValuation.b (F.EffectiveFormInjectiveCondition ⊞₂ entropyFiltration E.w.W F.X.V) (E.S.surjectiveIffValuation.isUnitIffEval F.univErase_2) + E.g.β * (E.Z ^ k)⁻¹
  linarith [key, hprodImpl]

end ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory

end
