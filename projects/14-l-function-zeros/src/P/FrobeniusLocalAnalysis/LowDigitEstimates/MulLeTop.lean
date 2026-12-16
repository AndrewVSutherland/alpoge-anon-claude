module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.MulLeTop
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.TopBound
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpIdentity3
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow3
public import P.GaloisPrimeEstimates.WitnessContexts.MemToListToNNReal
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.InvEqOneDivFixTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem mulLeTop_5 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → MeasurableBddAboveCarrier L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.P ^ r))
      (H : ∀ i, MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.MatrixPosCardBitsData m (b i) (q i)) → (∀ i, E.MatrixPosCardBitsData m (c i) (q i)) → (∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      IsUniformLocal (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      conePairing (E.S.polynomialIdentity (E.spanUniv b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ entropyFiltration E.w.W (fun ω (i : ι) => D i ω))) (E.S.polynomialIdentity (E.spanUniv c q X)) ≤ conePairing (E.S.polynomialIdentity (E.spanUniv b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ entropyFiltration E.w.W (fun ω (i : ι) => D i ω))) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (fun i => E.submoduleExpIdentity_3 r (D i) (H i) E.top))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, primeCondition_23⟩ := ArtinLSeries.LocalResolutionData.finrankBoundBound (L := L) κ (k + κ + 5)
  obtain ⟨c₂, hV⟩ := PowLeNatCastSelfTheory.mulLeTop_9 (L := L) κ
  obtain ⟨c₃, hN⟩ := ArtinLSeries.LocalResolutionData.powBoundInProof_42 (L := L) κ
  obtain ⟨c₄, onePointZMod_41⟩ := NeZeroMeasureTheoryTheory.topBound_2 (L := L)
  refine ⟨k₁, c₁ + c₂ + c₃ + c₄ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc flagInProof hCardBound_12 htop hU
  classical
  haveI := E.w.toExt.isDense
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ hZ1 (by omega : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≤ E.matrixInProof_11 := hE.1
  set X' : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i) := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))
  set D'' : ∀ i, MixedSampleSpace → expIdentity E.w.D E.top := fun i => E.submoduleExpIdentity_3 r (D i) (H i) E.top
  set W : ∀ i, MixedSampleSpace → expIdentity E.w.D E.top := fun i => E.coeffIdentity (D'' i) (X' i)
  set IsIntegralSubgroupCondition : MixedSampleSpace → ∀ i, expIdentity E.w.D (q i) := fun ω i => X' i ω
  set Dt : MixedSampleSpace → ι → expIdentity E.w.D (E.P ^ r) := fun ω i => D i ω
  set matrixInProof_38 : MixedSampleSpace → ι → expIdentity E.w.D (E.localResolutionData r) := fun ω i => H i ω
  set submoduleInProof_3 : MixedSampleSpace → ι → expIdentity E.w.D E.top := fun ω i => W i ω
  set submoduleExpIdentity_37 : MixedSampleSpace → ι → expIdentity E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨hVa, hVbImpl, hVc, hres, hiv, hHZ, hTotalDegreeEqBy⟩ :=
    hV E (hE.mono (by omega)) m r q X D H hι hr hCardBound_12 htop hU
  have hPowLeQ_3 : IsUniformLocal (pairVariables IsIntegralSubgroupCondition (pairVariables Dt matrixInProof_38)) := hVa
  have hUbImpl : IsUniformLocal (pairVariables IsIntegralSubgroupCondition submoduleInProof_3) := hVbImpl
  have hUc : IsUniformLocal (pairVariables submoduleExpIdentity_37 IsIntegralSubgroupCondition) := hVc
  have hJX : E.LocalResolutionDataCondition X := ExportDependsOnTheory.submoduleSubmoduleHA (show IsUniformLocal (pairVariables (fun ω (i : ι) => X i ω) (pairVariables Dt matrixInProof_38)) from hU)
  have hPullIdentity_3 : E.LocalResolutionDataCondition W := ExportDependsOnTheory.submoduleHASubmodule hUbImpl
  have hZu : IsUniformLocal IsIntegralSubgroupCondition := ExportDependsOnTheory.submoduleSubmoduleHA hPowLeQ_3
  have hMatrixIdentity_29 : IsUniformLocal (pairVariables Dt matrixInProof_38) := ExportDependsOnTheory.submoduleHASubmodule hPowLeQ_3
  have hValuationEqOne : IsUniformLocal Dt := ExportDependsOnTheory.submoduleSubmoduleHA hMatrixIdentity_29
  have hDInProof : IsUniformLocal submoduleExpIdentity_37 := ExportDependsOnTheory.submoduleSubmoduleHA hUc
  have hDInProof_2 : ∀ i, IsUniformLocal (X' i) := fun i => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := X')).1 hZu).1 i
  have coeffReverse : ∀ i, IsUniformLocal (W i) := fun i => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := W)).1 hPullIdentity_3).1 i
  have hDIdentity_4 : ∀ i, IsUniformLocal (D'' i) := fun i => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := D'')).1 hDInProof).1 i
  have hTopIdentity_22 : ∀ i, E.MatrixPosCardBitsData m (c i) E.top := fun i =>
    onePointZMod_41 E (hE.mono (by omega)) m (c i) (hc i).1 (hc i).2.1 (hc i).2.2.1 (hc i).2.2.2.1
  have hTopIdentity_25 : ∀ _ : ι, E.NumberFieldCloseLogHeightSetupData m r E.top := fun i => by
    refine IsGaloisNeZeroTheory_2.topInProof_18 E hr ?_
    have h1 := (hCardBound_12 i).1
    have hOneBound_29 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have h2 : (q i : ℝ) ≤ E.top := by exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ hOneBound_29) (htop i)
    linarith
  have e₁ := primeCondition_23 E (hE.mono (by omega)) m r c q (fun _ => E.top) X W hι hc hTopIdentity_22 flagInProof hCardBound_12 hTopIdentity_25 hJX hPullIdentity_3 hres
  have initInProof_2 : ∀ {a : MeasurableBddAboveCarrier L} {qq : ℕ}, E.MatrixPosCardBitsData m a qq → lamInProof E.w E.sc E.matrixInProof_11 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.logBound, E.hMulLeB, hf.2.2.2.1⟩
  have hSubmoduleMatrixEqBy : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer IsIntegralSubgroupCondition (E.spanUniv b q X') :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (initInProof_2 (hb i)) (hb i).2.2.2.2 (hDInProof_2 i)).mono (fun o o' h => congrFun h i)
  have hNoetherian : IsPolarToInvariants (E.spanUniv b q X') := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.matrixConditionSpan_3 E.w _ fun i _ =>
    E.ℛ.topInProof_2 (X' i) (initInProof_2 (hb i)) (hb i).2.2.2.2 (hDInProof_2 i)
  have hSubmoduleMatrixEqBy_2 : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer submoduleInProof_3 (E.spanUniv c (fun _ => E.top) W) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun i _ =>
      (E.ℛ.fix (W i) (initInProof_2 (hTopIdentity_22 i)) (hTopIdentity_22 i).2.2.2.2 (coeffReverse i)).mono (fun o o' h => congrFun h i)
  have hNB : IsPolarToInvariants (E.spanUniv c (fun _ => E.top) W) := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.matrixConditionSpan_3 E.w _ fun i _ =>
    E.ℛ.topInProof_2 (W i) (initInProof_2 (hTopIdentity_22 i)) (hTopIdentity_22 i).2.2.2.2 (coeffReverse i)
  have hDIdentity_3 : ∀ i o o', D i o = D i o' → H i o = H i o' → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    funext j
    show E.submoduleExpIdentity_3 r (D i) (H i) E.top o j = E.submoduleExpIdentity_3 r (D i) (H i) E.top o' j
    simp only [LocalResolutionData.submoduleExpIdentity_3]
    rw [RingHomSurjectiveValCastOfLtTheory.isLocalRingIffValuation_2 E r (D i) o j, RingHomSurjectiveValCastOfLtTheory.isLocalRingIffValuation_2 E r (D i) o' j, h1, h2]
  have hSubmoduleMatrixIdentity_45 : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (pairVariables Dt matrixInProof_38) (E.spanUniv c (fun _ => E.top) D'') :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (initInProof_2 (hTopIdentity_22 i)) (hTopIdentity_22 i).2.2.2.2 (hDIdentity_4 i)).mono (fun o o' h =>
        hDIdentity_3 i o o' (congrArg (fun p => p.1 i) h) (congrArg (fun p => p.2 i) h))
  have hMatrixConditionIdentity_9 : IsPolarToInvariants (E.spanUniv c (fun _ => E.top) D'') :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.matrixConditionSpan_3 E.w _ fun i _ =>
      E.ℛ.topInProof_2 (D'' i) (initInProof_2 (hTopIdentity_22 i)) (hTopIdentity_22 i).2.2.2.2 (hDIdentity_4 i)
  have hDloc : ArithmeticProofFramework.ResidueGeometry.Loc Dt := hValuationEqOne.1
  have hcomapEq : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (pairVariables Dt matrixInProof_38) (entropyFiltration E.w.W Dt) :=
    (ArithmeticProofFramework.ResidueGeometry.submoduleMatrix_3 hDloc).mono (fun o o' h => congrArg Prod.fst h)
  have hMatrixConditionEqQuantitative : IsPolarToInvariants (entropyFiltration E.w.W Dt) := (ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 (h := E.w.toSubmoduleMaskElimMaskData) hDloc).topInProof_2
  have hLocIdentity_17 : ArithmeticProofFramework.ResidueGeometry.Loc IsIntegralSubgroupCondition := hZu.1
  have hQuantitativeIdentity : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (entropyFiltration E.w.W IsIntegralSubgroupCondition) := ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 hLocIdentity_17
  obtain ⟨u', hu', ho', hHuHo_2, hHuHo⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) hPowLeQ_3 (1 : ℝ≥0)
  obtain ⟨u'', hu'', hPowEqHo, hUHu_2, hUHu⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) hUbImpl (1 : ℝ≥0)
  simp only [one_smul] at ho' hHuHo_2 hHuHo hPowEqHo hUHu
  have hKA : L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W IsIntegralSubgroupCondition) u' (E.spanUniv b q X' ⊞₂ entropyFiltration E.w.W Dt) :=
    ho'.stepInProof (hHuHo_2 _ hSubmoduleMatrixEqBy) (hHuHo _ hMatrixConditionEqQuantitative hcomapEq)
  have hTopIdentity_10 : L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W IsIntegralSubgroupCondition) u' (E.spanUniv c (fun _ => E.top) D'') := hHuHo _ hMatrixConditionIdentity_9 hSubmoduleMatrixIdentity_45
  have depInProof_135 : L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W IsIntegralSubgroupCondition) u'' (E.spanUniv c (fun _ => E.top) W) := hUHu _ hNB hSubmoduleMatrixEqBy_2
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ hZ1 (by omega : κ ≤ c₁ + c₂ + c₃ + c₄ + k + κ + 20)).trans hE.2.1)
  have hsh := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_15 E.ℛ (a := c) (X := D'') (X' := W) (Z := IsIntegralSubgroupCondition) hν (by omega)
    (fun i => initInProof_2 (hTopIdentity_22 i)) (fun i => (hTopIdentity_22 i).2.2.2.2) (fun i => (hTopIdentity_22 i).2.2.2.2) hUc coeffReverse
    (by rw [ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.H hZu]; exact hHZ) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => lieLeNorm (E.w.linearIndependentMemSubmodule 1) (z i)) hiv
  have hASImpl := ArtinLSeries.LamDenseIsDenseLamData.matrixBound_56 E.S hQuantitativeIdentity hu' hu'' ho' hPowEqHo hKA hTopIdentity_10 depInProof_135 hsh
  have overIndep_2 : ArithmeticProofFramework.ResidueGeometry.Indep IsIntegralSubgroupCondition Dt :=
    (ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.pEqZero hPowLeQ_3).mono (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule _)
      (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjective _ _)
  have hA0Impl : conePairing (E.spanUniv b q X') (entropyFiltration E.w.W Dt) = 0 := (matrixIdentity_19 overIndep_2 hSubmoduleMatrixEqBy).2
  have hnA : radius (E.spanUniv b q X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m b q X' hι hb hDInProof_2
  have hAddBound_16 : radius (entropyFiltration E.w.W Dt) ^ 2 ≤ E.Z ^ (κ + 5) := by
    rw [ArtinLSeries.LocalResolutionData.powEqLog E Dt hValuationEqOne]; exact hTotalDegreeEqBy
  have hnα : radius (E.spanUniv b q X' ⊞₂ entropyFiltration E.w.W Dt) ≤ E.Z ^ (κ + 3) := by
    have hsq := powEqMatrix (E.spanUniv b q X') (entropyFiltration E.w.W Dt)
    rw [hA0Impl] at hsq
    have h0 : 0 ≤ radius (E.spanUniv b q X' ⊞₂ entropyFiltration E.w.W Dt) := dist_nonneg
    have hMvPolynomialDistinct_9 : 0 ≤ radius (E.spanUniv b q X') := dist_nonneg
    have hA2 : radius (E.spanUniv b q X') ^ 2 ≤ E.Z ^ (2 * κ + 2) := by
      calc radius (E.spanUniv b q X') ^ 2 ≤ (E.Z ^ (κ + 1)) ^ 2 := pow_le_pow_left₀ hMvPolynomialDistinct_9 hnA 2
        _ = E.Z ^ (2 * κ + 2) := by ring
    have p1 : E.Z ^ (2 * κ + 2) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ hZ1 (by omega)
    have p2 : E.Z ^ (κ + 5) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ hZ1 (by omega)
    have p3Impl : 2 * E.Z ^ (2 * κ + 5) ≤ (E.Z ^ (κ + 3)) ^ 2 := by
      have : (E.Z ^ (κ + 3)) ^ 2 = E.Z * E.Z ^ (2 * κ + 5) := by ring
      rw [this]
      have : (0 : ℝ) ≤ E.Z ^ (2 * κ + 5) := by positivity
      nlinarith [E.hZBound]
    have hle : radius (E.spanUniv b q X' ⊞₂ entropyFiltration E.w.W Dt) ^ 2 ≤ (E.Z ^ (κ + 3)) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 hle
  have i2Impl := (abs_le.1 (matrixLeDist_2 (E.S.polynomialIdentity (E.spanUniv b q X' ⊞₂ entropyFiltration E.w.W Dt)) (E.S.polynomialIdentity (E.spanUniv c q X))
    (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) W)))).2
  rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes] at i2Impl
  have hm1 : radius (E.spanUniv b q X' ⊞₂ entropyFiltration E.w.W Dt) *
      dist (E.S.polynomialIdentity (E.spanUniv c q X)) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) W)) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα e₁ dist_nonneg (by positivity)
  have he := RingHomSurjectiveValCastOfLtTheory.powBoundInProof_209 E (j := k + κ + 5) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.valuePos.le (by positivity)
  have hm2Impl : radius (E.spanUniv b q X' ⊞₂ entropyFiltration E.w.W Dt) * (E.sc.e * E.sc.T ^ 2) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + κ + 5 = (κ + 3) + (k + 2) by ring, pow_add E.Z (κ + 3) (k + 2)]
    have : E.Z ^ (κ + 3) ≠ 0 := pow_ne_zero _ hZ0.ne'
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  have h2 : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [show k + 2 = k + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
    have hAlgebraicIndependentGt : E.Z⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.hZBound])
    have hk0Impl : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos hZ0 k)
    have hInvNonnegIdentity_6 : (0 : ℝ) ≤ E.Z⁻¹ := inv_nonneg.2 hZ0.le
    have hx2 : E.Z⁻¹ * E.Z⁻¹ ≤ 1 / 16 := by nlinarith
    have hx3 := mul_le_mul_of_nonneg_left hx2 hk0Impl.le
    nlinarith
  have key : conePairing (E.S.polynomialIdentity (E.spanUniv b q X' ⊞₂ entropyFiltration E.w.W Dt)) (E.S.polynomialIdentity (E.spanUniv c q X)) ≤
      conePairing (E.S.polynomialIdentity (E.spanUniv b q X' ⊞₂ entropyFiltration E.w.W Dt)) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) D'')) + (E.Z ^ k)⁻¹ := by
    linarith
  exact key

end ArtinLSeries.LocalResolutionData.InvEqOneDivFixTheory

end
