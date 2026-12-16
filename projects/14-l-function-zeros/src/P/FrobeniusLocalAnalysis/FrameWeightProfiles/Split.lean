module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.FinrankBoundGt
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PiSplitAtProdProdProdComm
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.SubmoduleMatrix
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LocalResolutionDataNeZero2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLeSum
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Reindex
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IInfCongrConeEq
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.ToExtPushNegTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem split (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ infinitePlaceInProof k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ f : κ → LocalResolutionData.MvPolynomialSubringCondition L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → detEqFromCols k = detEqFromCols k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.univRange (LocalResolutionData.univFilter_19 detEqFromCols f b) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.NumberFieldCloseLogHeightSetupData m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      conePairing (E.spanUniv_21 detEqFromCols f q' Xb ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) (E.submoduleInProof_159 detEqFromCols N X Xb) ≤ E.cardLog κ q + (E.Z ^ k)⁻¹ := by
  intro infinitePlaceInProof k
  obtain ⟨k', c₁, h₁⟩ := LocalResolutionData.localResolutionDataNeZero_3 (L := L) infinitePlaceInProof k
  obtain ⟨c₂, h₂⟩ := LocalResolutionData.localResolutionDataSubring hH k'
  obtain ⟨c₃, h₃⟩ := LocalResolutionData.valuationPrimesBound (L := L) infinitePlaceInProof
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF f hf hd r N ht hr hS hq hN
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (le_max_left _ _)
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have hMonoIdentity : E.SubringLamCondition c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have hU := (ArtinLSeries.IsGaloisProdCongrTheory.liftInProof_4 E detEqFromCols m q q' X Xb infinitePlaceInProof hF).1
  obtain ⟨hm1, realInProof_34, -, hAddBound_27, -, -, hLoc_4, -, hHnormal, -, -, -⟩ := hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast realInProof_34.trans E.hZLeSc
  have hz1Impl : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have inlInr : N ≠ 0 := by
    rintro rfl
    exact NeZero.ne q' (by rw [hq, zero_mul])
  haveI : NeZero N := ⟨inlInr⟩
  set T : MixedSampleSpace → ι → expIdentity E.w.D q' := fun o b => Xb b o with hTdef
  set T' : MixedSampleSpace → κ → expIdentity E.w.D q := fun o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o with updateInProof_23
  set V : MixedSampleSpace → ι → expIdentity E.w.D N := fun o b => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) N (E.w.submoduleInProof_5 1 (Xb b) o) with hVdef
  have hUp : IsUniformLocal (pairVariables T T') := hU
  have hUT : IsUniformLocal T := IsUniformLocal.computableGt hUp
  have hUT' : IsUniformLocal T' := IsUniformLocal.snd hUp
  have hUbImpl : ∀ b, IsUniformLocal (Xb b) := fun b => IsUniformLocal.ackMembership hUT b
  have hHUT := ModEqAndModEqIffModEqMulOfTheory.finrankBoundGt_4 E Xb hUT r N hq hN
  have hUV : IsUniformLocal V := IsUniformLocal.snd hHUT
  have hNormLeT_2 : IsDeterminedBy V T := by
    intro ω ω' h
    funext b
    have hb : Xb b ω = Xb b ω' := congrFun h b
    simp only [hVdef]
    change expIdentity_2 (E.w.linearIndependentMemSubmodule 1) N (lieLeNorm (E.w.linearIndependentMemSubmodule 1) (Xb b ω)) = expIdentity_2 (E.w.linearIndependentMemSubmodule 1) N (lieLeNorm (E.w.linearIndependentMemSubmodule 1) (Xb b ω'))
    rw [hb]
  set G : ι → LocalResolutionData.MvPolynomialSubringCondition L := fun b => LocalResolutionData.univFilter_19 detEqFromCols f b with hGdef
  have hG : ∀ b τ j, G b τ j ≤ m := by
    intro b τ j
    show ∑ k ∈ Finset.univ.filter (fun k => detEqFromCols k = b), f k τ j ≤ m
    by_cases h0 : ∃ k₀ ∈ Finset.univ.filter (fun k => detEqFromCols k = b), f k₀ τ j ≠ 0
    · obtain ⟨k₀, hk₀, hNeInProof⟩ := h0
      rw [Finset.sum_eq_single_of_mem k₀ hk₀ fun k hk hkkImpl => ?_]
      · exact hf k₀ τ j
      · have e1 := (Finset.mem_filter.1 hk).2
        have e2 := (Finset.mem_filter.1 hk₀).2
        exact hd k₀ k (Ne.symm hkkImpl) (e2.trans e1.symm) τ j hNeInProof
    · push_neg at h0
      rw [Finset.sum_eq_zero h0]
      exact Nat.zero_le _
  have hSubalgebraIdentity_5 : ∀ b, E.MatrixPosCardBitsData m (E.idealInclusion (G b)) q' := fun b => E.idealInclusion_3 (G b) (hG b) hm1 hmn realInProof_34 hHnormal
  have initInProof_2 : ∀ b, lamInProof E.w E.sc E.matrixInProof_11 E.B m (E.idealInclusion (G b)) :=
    fun b => ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, (hSubalgebraIdentity_5 b).2.2.2.1⟩
  have hMulBound_31 : ∀ b, E.coneAckMembershipNe (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) = E.idealInclusion (G b) := by
    intro b
    funext τ k μ
    simp only [LocalResolutionData.coneAckMembershipNe, LocalResolutionData.idealInclusion]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have evalInProof_33 : ∀ b, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (E.idealInclusion (G b)) := by
    intro b
    have h := h₂ E monicInProof_35 m r (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) (G b) hm1 realInProof_34 hmn hr (hG b)
      (by rw [hMulBound_31]; exact (hSubalgebraIdentity_5 b).2.2.2.1) (by rw [hMulBound_31]; intro _ _ _; exact le_rfl) (ht b)
    rwa [hMulBound_31] at h
  have hPairIdentityIdentity_6 : ∀ b, IsFixedByStabilizer T (E.ℛ.fractionRingAlgebraMap (E.idealInclusion (G b)) q' (Xb b)) := by
    intro b g hg
    refine E.ℛ.fix (Xb b) (initInProof_2 b) hHnormal (hUbImpl b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have hOfAddIdentity : IsFixedByStabilizer T (E.spanUniv_21 detEqFromCols f q' Xb) := (submoduleMatrixIsClosed T).1.spanInProof fun b _ => hPairIdentityIdentity_6 b
  have cardInProof_126 := ZeroFreeHalfPlane.Field.Ext.isClosedMatrixCondition E.w.toExt
  have hMatrixConditionIdentity_3 : SmulBoxSpanDisjointUnionRightData {x : E.w.W.M.F | IsPolarToInvariants x} := ⟨by
      have h0 := matrixCondition (W := E.w.W) (Loc.rootSharpMordellConjecture hUT'.1 (Z' := fun _ : MixedSampleSpace => ()) (fun _ _ _ => rfl))
      rwa [valueEqZero_20] at h0, fun c x hx => cardInProof_126.2.2 c x hx, fun x hx y hy => cardInProof_126.2.1 x y hx hy⟩
  have minpolyInProof_4 : IsPolarToInvariants (E.spanUniv_21 detEqFromCols f q' Xb) :=
    hMatrixConditionIdentity_3.spanInProof fun b _ => E.ℛ.topInProof_2 (Xb b) (initInProof_2 b) hHnormal (hUbImpl b)
  have analyticAtInProof_74 : IsFixedByStabilizer T' (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := submoduleMatrix_3 hUT'.1
  have hAN : IsPolarToInvariants (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := matrixCondition hUT'.1
  have hFixingSubgroup : IsFixedByStabilizer T (entropyFiltration E.w.W V) := IsFixedByStabilizer.mono (submoduleMatrix_3 hUV.1) hNormLeT_2
  have ratFunc_85 : IsPolarToInvariants (entropyFiltration E.w.W V) := matrixCondition hUV.1
  have overIndep_2 : ArithmeticProofFramework.ResidueGeometry.Indep V T' := (IsUniformLocal.pEqZero hUp).mono hNormLeT_2 (fun _ _ h => h)
  have linkInProof_3 : E.submoduleInProof_159 detEqFromCols N X Xb = entropyFiltration E.w.W V ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb := (entropyFiltration_pair_and_orthogonal_of_indep (W := E.w.W) overIndep_2).1
  have hsplit := ArtinLSeries.IsGaloisProdCongrTheory.submoduleMatrix_18 E.w hUp hOfAddIdentity hFixingSubgroup analyticAtInProof_74 analyticAtInProof_74 minpolyInProof_4 ratFunc_85 hAN hAN
  have hnA : conePairing (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) = E.cardLog κ q := by
    rw [matrixEqPow, show E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb = entropyFiltration E.w.W T' from rfl, LocalResolutionData.powEqLog E T' hUT',
      LocalResolutionData.cardLog, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have hLogIdentity_34 : Real.log (Fintype.card (ι → expIdentity E.w.D N)) ≤ E.Z ^ infinitePlaceInProof := by
    refine le_trans ?_ hLoc_4
    rw [LocalResolutionData.cardLog, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow, ← mul_assoc]
    have hLogBound_45 : (N : ℝ) ≤ q' := by
      rw [hq]
      exact_mod_cast Nat.le_mul_of_pos_right N (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.P)) r)
    have hN1 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero inlInr
    gcongr
  have hSupportIdentity_3 : radius (entropyFiltration E.w.W V) ≤ E.Z ^ infinitePlaceInProof := by
    have h2 := LocalResolutionData.powEqLog E V hUV
    have hp : (1 : ℝ) ≤ E.Z ^ infinitePlaceInProof := one_le_pow₀ hz1Impl
    have h0 := valueNonneg (entropyFiltration E.w.W V)
    nlinarith
  have hValuationPrimesDistinct : E.valuationPrimes (entropyFiltration E.w.W V) := by
    have h := h₃ E hMonoIdentity (ν := Empty) (μ := Unit) m (fun _ => 0) (fun _ => 1) (fun _ _ => 0)
      (fun _ => ι → expIdentity E.w.D N) (fun _ => V) (fun _ => 0) (fun _ => 1)
      (by simp only [Fintype.card_empty, Nat.cast_zero]; positivity)
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ hz1Impl)
      (fun e => e.elim) (fun e => e.elim) (fun _ => hUV) (fun _ => hLogIdentity_34) (fun e => e.elim) (fun _ => le_rfl)
    simpa [Finset.univ_eq_empty, Finset.univ_unique] using h
  have dualInProof_86 := h₁ E hCoeffMemExpBound (ν := ι) m r (fun b => E.idealInclusion (G b)) (fun _ => q') Xb (fun b => E.finrankBound r (Xb b)) V
    (entropyFiltration E.w.W V) hAddBound_27 realInProof_34 hr hSubalgebraIdentity_5 evalInProof_33 (fun _ => hS) hUT hHUT
    (fun b => by rw [ENNRealIsDenseTheory.valueEqZero_28 (fun o h => h rfl)]; linarith [E.sc.valuePos_2]) hValuationPrimesDistinct hSupportIdentity_3
    (submoduleMatrix_3 hUV.1)
  have hred := E.S.res.matrixBound_4 (E.spanUniv_21 detEqFromCols f q' Xb) (entropyFiltration E.w.W V)
  rw [linkInProof_3, hsplit.2, hnA]
  have : conePairing (E.spanUniv_21 detEqFromCols f q' Xb) (entropyFiltration E.w.W V) ≤ (E.Z ^ k)⁻¹ := hred.trans dualInProof_86
  linarith

end ArtinLSeries.ToExtPushNegTheory

end
