module
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.SubmoduleMatrix
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PiSplitAtProdProdProdComm
public import P.GaloisResidueFamilies.DepthFamilyDistances.PowLeMatrix
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringNeZero
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisProdCongrTheory.ToNNRealCoeToNNRealTheory.IsGaloisREqTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixBound_101 : ∀ infinitePlaceInProof : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ (Θ : ι → MeasurableBddAboveCarrier L) (s : ℝ), (∀ b, MeasurableBddAboveCarrier.subringInProof_3 E.g m (Θ b)) → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : MeasurableBddAboveCarrier L) (k₁ : κ), E.MatrixPosCardBitsData m a q →
      -(E.sc.e * E.sc.T ^ 2) ≤ conePairing (E.ℛ.fractionRingAlgebraMap a q (X k₁)) (boxSum (Finset.univ.filter fun b => b ≠ detEqFromCols k₁) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂
          (s / E.A).toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := by
  intro infinitePlaceInProof
  refine ⟨infinitePlaceInProof + 1, ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF Θ s hdiscInProof_2 hsA _ a k₁ elimSym_2
  classical
  haveI := E.w.isDense
  obtain ⟨hU, hfunImpl⟩ := liftInProof_4 E detEqFromCols m q q' X Xb infinitePlaceInProof hF
  obtain ⟨_, _, hPullEqCover, _, _, hPowerSeries_11, _, hALeAdd, hHcardHstalk, _, _, _⟩ := hF
  set k := detEqFromCols k₁ with hk
  let Ab : MixedSampleSpace → (κ → expIdentity E.w.D q) := fun o j => E.submoduleExpIdentity_10 detEqFromCols X Xb j o
  let T : MixedSampleSpace → expIdentity E.w.D q' × (κ → expIdentity E.w.D q) := fun o => (Xb k o, Ab o)
  let T' : MixedSampleSpace → ({b // b ≠ k} → expIdentity E.w.D q') := fun o b => Xb b.1 o
  let e₁ : (ι → expIdentity E.w.D q') × (κ → expIdentity E.w.D q) ≃
      (expIdentity E.w.D q' × ({b // b ≠ k} → expIdentity E.w.D q')) × (κ → expIdentity E.w.D q) :=
    Equiv.prodCongr (Equiv.piSplitAt k (fun _ => expIdentity E.w.D q')) (Equiv.refl _)
  let e₂ : (expIdentity E.w.D q' × ({b // b ≠ k} → expIdentity E.w.D q')) × (κ → expIdentity E.w.D q) ≃
      (expIdentity E.w.D q' × (κ → expIdentity E.w.D q)) × ({b // b ≠ k} → expIdentity E.w.D q') :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      (Equiv.prodAssoc _ _ _).symm)
  have hTT : IsUniformLocal (pairVariables T T') := by
    have h := ExportDependsOnTheory.submoduleIndep hU (e₁.trans e₂)
    convert h using 1
    funext o
    rfl
  have hUX : IsUniformLocal (fun o k' => X k' o) := ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun o b => Xb b o) hPullEqCover
  have hToNNReal_6 : IsUniformLocal (fun o b => Xb b o) := ExportDependsOnTheory.submoduleHASubmodule (E := fun o k' => X k' o) hPullEqCover
  have hUkImpl : IsUniformLocal (X k₁) := ((iffCardSubmoduleIndep (E := fun k' => X k')).1 hUX).1 k₁
  have hUbImpl : ∀ b, IsUniformLocal (Xb b) := ((iffCardSubmoduleIndep (E := fun b => Xb b)).1 hToNNReal_6).1
  have hLocIdentity_28 : Loc Ab := (ExportDependsOnTheory.submoduleHASubmodule (E := fun o b => Xb b o) hU).1
  have hEqInProof_37 : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨elimSym_2.1, elimSym_2.2.1, E.g, E.logBound, E.hMulLeB, elimSym_2.2.2.2.1⟩
  have hExpBound_12 : ∀ b, lamInProof E.w E.sc E.matrixInProof_11 E.B m (Θ b) := fun b =>
    ⟨elimSym_2.1, elimSym_2.2.1, E.g, E.logBound, E.hMulLeB, hdiscInProof_2 b⟩
  set x := E.ℛ.fractionRingAlgebraMap a q (X k₁) with hx
  set t : ℝ≥0 := (s / E.A).toNNReal with ht
  set x' := t • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb with hx'
  set u' := boxSum (Finset.univ.filter fun b => b ≠ k) (fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) with hu'
  have hNormLeT : IsDeterminedBy (X k₁) T := by
    intro ω ω' h
    apply (hfunImpl k₁).1 ω ω'
    have h1 : Xb k ω = Xb k ω' := congrArg Prod.fst h
    have h2 : Ab ω = Ab ω' := congrArg Prod.snd h
    exact Prod.ext h1 (congrFun h2 k₁)
  have hMulNonneg_2 : IsDeterminedBy Ab T := fun ω ω' h => congrArg Prod.snd h
  have hxF : IsFixedByStabilizer T x := (E.ℛ.fix (X k₁) hEqInProof_37 hALeAdd hUkImpl).mono hNormLeT
  have hxNImpl : IsPolarToInvariants x := E.ℛ.topInProof_2 (X k₁) hEqInProof_37 hALeAdd hUkImpl
  have analyticAtInProof_74 : E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb = entropyFiltration E.w.W Ab := rfl
  have hValueIdentity_2 : IsFixedByStabilizer T x' := by
    have h0 : IsFixedByStabilizer T (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := by rw [analyticAtInProof_74]; exact (submoduleMatrix_3 hLocIdentity_28).mono hMulNonneg_2
    intro g hg
    rw [hx', smul_comm, h0 g hg]
  have matrixCondition_100 : IsPolarToInvariants x' := by rw [hx', analyticAtInProof_74]; exact (matrixCondition hLocIdentity_28).smul t
  have hSubmoduleMatrixEqBy_6 : IsFixedByStabilizer T' u' := by
    refine ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory.submoduleMatrixGtSpan E.w _ fun b hb => ?_
    refine (E.ℛ.fix (Xb b) (hExpBound_12 b) hHcardHstalk (hUbImpl b)).mono ?_
    intro ω ω' h
    exact congrFun h ⟨b, (Finset.mem_filter.1 hb).2⟩
  have matrixCondition_95 : IsPolarToInvariants u' :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory.matrixConditionSpan E.w _ fun b _ => E.ℛ.topInProof_2 (Xb b) (hExpBound_12 b) hHcardHstalk (hUbImpl b)
  have h0F : IsFixedByStabilizer T' (0 : E.w.W.M.F) := by
    have h := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory.submoduleMatrixGtSpan (Z := T') E.w (∅ : Finset ι)
      (u := fun b => E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) (fun b hb => absurd hb (Finset.notMem_empty b))
    simpa [boxSum] using h
  have hLtOfLeOfLtIdentity_2 : IsPolarToInvariants (0 : E.w.W.M.F) := ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.matrixCondition_3
  have hsplit := (submoduleMatrix_18 E.w hTT hxF hValueIdentity_2 h0F hSubmoduleMatrixEqBy_6 hxNImpl matrixCondition_100 hLtOfLeOfLtIdentity_2 matrixCondition_95).2
  rw [ArithmeticProofFramework.RadialMetricAction.boxEqTop, ArithmeticProofFramework.RadialMetricAction.matrixEqZero_2, add_zero] at hsplit
  have hgoal : conePairing x (u' ⊞₂ x') = ↑t * conePairing x (entropyFiltration E.w.W Ab) := by
    rw [ArithmeticProofFramework.RadialMetricAction.boxMidIdentityEq, hsplit, hx', analyticAtInProof_74, ArithmeticProofFramework.RadialMetricAction.matrixIdentity_2]
  rw [hgoal]
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have zeroRe_2 : H Ab ≤ E.sc.T ^ 2 := by
    have h1 : H Ab ≤ Real.log (Fintype.card (κ → expIdentity E.w.D q)) := ZeroFreeHalfPlane.logBound_3 hLocIdentity_28
    have h2 : Real.log (Fintype.card (κ → expIdentity E.w.D q)) = E.cardLog κ q := by
      simp only [LocalResolutionData.cardLog, expIdentity, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    have h3 : E.Z ^ infinitePlaceInProof ≤ E.sc.T :=
      (pow_le_pow_right₀ hZ1 (Nat.le_succ infinitePlaceInProof)).trans hE.2.1
    have h4 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    linarith
  have hN := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.mulLeMatrix E.ℛ hc1 hEqInProof_37 hALeAdd hUkImpl hLocIdentity_28 zeroRe_2
  have ht0Impl : (0 : ℝ) ≤ t := t.2
  have ht1Impl : (t : ℝ) ≤ 1 := by
    rw [ht, Real.coe_toNNReal']
    exact max_le (div_le_one_of_le₀ hsA (NNReal.coe_nonneg _)) zero_le_one
  have hEBound : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.valuePos.le (sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left hN ht0Impl
  have h6Impl := mul_le_mul_of_nonneg_right ht1Impl hEBound
  nlinarith

end ArtinLSeries.IsGaloisProdCongrTheory.ToNNRealCoeToNNRealTheory.IsGaloisREqTheory

end
