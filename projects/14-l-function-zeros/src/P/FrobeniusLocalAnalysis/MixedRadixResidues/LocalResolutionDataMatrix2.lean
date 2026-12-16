module
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.NeZeroPowNeZeroGt
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.MulLeTop2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpIdentity3
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow3
public import P.GaloisPrimeEstimates.WitnessContexts.MemToListToNNReal
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisNeZeroTheory_3

set_option maxHeartbeats 800000 in
theorem localResolutionDataMatrix_6 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → MeasurableBddAboveCarrier L) (s : MeasurableBddAboveCarrier L) (G : Matrix ι ι ℤ)
      (mvPolynomialGt_2 naturalInProof_52 : ι → ℕ) [∀ i, NeZero (mvPolynomialGt_2 i)] [∀ i, NeZero (naturalInProof_52 i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i)) (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.MatrixPosCardBitsData m (a i) (mvPolynomialGt_2 i)) → (∀ i, E.MatrixPosCardBitsData m s (naturalInProof_52 i)) → (∀ i, E.MatrixPosCardBitsData m (c i) E.top) →
      (∀ i, E.P ^ r ∣ mvPolynomialGt_2 i) → (∀ i, E.P ^ r ∣ naturalInProof_52 i) → (∀ i, naturalInProof_52 i * E.Υ ≤ mvPolynomialGt_2 i) → (∀ i, mvPolynomialGt_2 i * E.Υ ≤ E.top) →
      IsUniformLocal (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      conePairing (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 (fun i => computableGtSub (X i) (D i)) ⊞₂ E.spanUniv (fun _ => s) naturalInProof_52 D))
               (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_13 E G (submoduleExpIdentity_7 E G r D H) (fun i => computableGtSub (X i) (D i))))) ≤
        conePairing (E.S.polynomialIdentity (E.spanUniv a mvPolynomialGt_2 (fun i => computableGtSub (X i) (D i)) ⊞₂ E.spanUniv (fun _ => s) naturalInProof_52 D)) (E.S.polynomialIdentity (E.spanUniv c (fun _ => E.top) (submoduleExpIdentity_7 E G r D H))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hV⟩ := TopIsGaloisTheory.mulLeTop_8 (L := L) κ
  obtain ⟨c₂, hN⟩ := ArtinLSeries.LocalResolutionData.powBoundInProof_42 (L := L) κ
  refine ⟨c₁ + c₂ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r a c s G mvPolynomialGt_2 naturalInProof_52 _ _ X D H hι hr h01Impl hdetImpl ha hs hc hdimLe_2 hdInProof hDX hXEqTop hU
  classical
  haveI := E.w.toExt.isDense
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ hZ1 (by omega : c₁ + c₂ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + k + κ + 20 ≤ E.matrixInProof_11 := hE.1
  have hRLePow : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have dualCondition_5 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
    have hh : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := (hr.trans dualCondition_5).trans (Nat.le_ceil _)
    exact_mod_cast hh
  set X' : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i) := fun i => computableGtSub (X i) (D i) with hX'
  set D'' : ι → MixedSampleSpace → expIdentity E.w.D E.top := submoduleExpIdentity_7 E G r D H with hD''
  set W : ι → MixedSampleSpace → expIdentity E.w.D E.top := submoduleExpIdentity_13 E G D'' X' with hW
  set IsIntegralSubgroupCondition : MixedSampleSpace → ∀ i, expIdentity E.w.D (mvPolynomialGt_2 i) := fun ω i => X' i ω
  set Dt : MixedSampleSpace → ∀ i, expIdentity E.w.D (naturalInProof_52 i) := fun ω i => D i ω
  set matrixInProof_38 : MixedSampleSpace → ι → expIdentity E.w.D (E.localResolutionData r) := fun ω i => H i ω
  set submoduleInProof_3 : MixedSampleSpace → ι → expIdentity E.w.D E.top := fun ω i => W i ω
  set submoduleExpIdentity_37 : MixedSampleSpace → ι → expIdentity E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨hM1, hM2, hM3, varsX_2⟩ := neZeroPowNeZeroGt E G r X D H hRLePow hdInProof hdetImpl hU
  obtain ⟨hVc, hiv, hHZ⟩ :=
    hV E (hE.mono (by omega)) r G mvPolynomialGt_2 naturalInProof_52 X D H hι hr h01Impl hdetImpl hdimLe_2 hdInProof hDX hXEqTop hU
  have hPowLeQ_3 : IsUniformLocal (pairVariables IsIntegralSubgroupCondition (pairVariables Dt matrixInProof_38)) := hM3
  have hUbImpl : IsUniformLocal (pairVariables IsIntegralSubgroupCondition submoduleInProof_3) := varsX_2
  have hUc : IsUniformLocal (pairVariables submoduleExpIdentity_37 IsIntegralSubgroupCondition) := hVc
  have hPullIdentity_3 : E.LocalResolutionDataCondition W := hM2
  have hZu : IsUniformLocal IsIntegralSubgroupCondition := ExportDependsOnTheory.submoduleSubmoduleHA hPowLeQ_3
  have hMatrixIdentity_29 : IsUniformLocal (pairVariables Dt matrixInProof_38) := ExportDependsOnTheory.submoduleHASubmodule hPowLeQ_3
  have hValuationEqOne : IsUniformLocal Dt := ExportDependsOnTheory.submoduleSubmoduleHA hMatrixIdentity_29
  have hDInProof : IsUniformLocal submoduleExpIdentity_37 := ExportDependsOnTheory.submoduleSubmoduleHA hUc
  have hDInProof_2 : ∀ i, IsUniformLocal (X' i) := hM1
  have coeffReverse : ∀ i, IsUniformLocal (W i) := fun i => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := W)).1 hPullIdentity_3).1 i
  have hDi : ∀ i, IsUniformLocal (D i) := fun i => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := D)).1 hValuationEqOne).1 i
  have hDIdentity_4 : ∀ i, IsUniformLocal (D'' i) := fun i => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := D'')).1 hDInProof).1 i
  have initInProof_2 : ∀ {b : MeasurableBddAboveCarrier L} {qq : ℕ}, E.MatrixPosCardBitsData m b qq → lamInProof E.w E.sc E.matrixInProof_11 E.B m b :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.logBound, E.hMulLeB, hf.2.2.2.1⟩
  have hSubmoduleMatrixEqBy : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer IsIntegralSubgroupCondition (E.spanUniv a mvPolynomialGt_2 X') :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (initInProof_2 (ha i)) (ha i).2.2.2.2 (hDInProof_2 i)).mono (fun o o' h => congrFun h i)
  have hSubgroupAbcAndLogarithmic : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (pairVariables Dt matrixInProof_38) (E.spanUniv (fun _ => s) naturalInProof_52 D) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun i _ =>
      (E.ℛ.fix (D i) (initInProof_2 (hs i)) (hs i).2.2.2.2 (hDi i)).mono (fun o o' h => congrArg (fun p => p.1 i) h)
  have hNS : IsPolarToInvariants (E.spanUniv (fun _ => s) naturalInProof_52 D) := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.matrixConditionSpan_3 E.w _ fun i _ =>
    E.ℛ.topInProof_2 (D i) (initInProof_2 (hs i)) (hs i).2.2.2.2 (hDi i)
  have hSubmoduleMatrixEqBy_2 : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer submoduleInProof_3 (E.spanUniv c (fun _ => E.top) W) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun i _ =>
      (E.ℛ.fix (W i) (initInProof_2 (hc i)) (hc i).2.2.2.2 (coeffReverse i)).mono (fun o o' h => congrFun h i)
  have hNB : IsPolarToInvariants (E.spanUniv c (fun _ => E.top) W) := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.matrixConditionSpan_3 E.w _ fun i _ =>
    E.ℛ.topInProof_2 (W i) (initInProof_2 (hc i)) (hc i).2.2.2.2 (coeffReverse i)
  have hDIdentity_3 : ∀ i o o', (∀ l, D l o = D l o') → (∀ l, H l o = H l o') → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    have hres : ∀ l, E.finrankBound r (D l) o = E.finrankBound r (D l) o' := fun l => by
      funext j
      rw [RingHomSurjectiveValCastOfLtTheory.isLocalRingIffValuation_2, RingHomSurjectiveValCastOfLtTheory.isLocalRingIffValuation_2, h1 l]
    show submoduleExpIdentity_7 E G r D H i o = submoduleExpIdentity_7 E G r D H i o'
    funext j
    simp only [submoduleExpIdentity_7, LocalResolutionData.submoduleExpIdentity_6, hres, h2 i]
  have hSubmoduleMatrixIdentity_45 : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (pairVariables Dt matrixInProof_38) (E.spanUniv c (fun _ => E.top) D'') :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (initInProof_2 (hc i)) (hc i).2.2.2.2 (hDIdentity_4 i)).mono (fun o o' h =>
        hDIdentity_3 i o o' (fun l => congrArg (fun p => p.1 l) h) (fun l => congrArg (fun p => p.2 l) h))
  have hMatrixConditionIdentity_9 : IsPolarToInvariants (E.spanUniv c (fun _ => E.top) D'') :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.matrixConditionSpan_3 E.w _ fun i _ =>
      E.ℛ.topInProof_2 (D'' i) (initInProof_2 (hc i)) (hc i).2.2.2.2 (hDIdentity_4 i)
  have hLocIdentity_17 : ArithmeticProofFramework.ResidueGeometry.Loc IsIntegralSubgroupCondition := hZu.1
  have hQuantitativeIdentity : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (entropyFiltration E.w.W IsIntegralSubgroupCondition) := ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 hLocIdentity_17
  obtain ⟨u', hu', ho', hHuHo_2, hHuHo⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) hPowLeQ_3 (1 : ℝ≥0)
  obtain ⟨u'', hu'', hPowEqHo, hUHu_2, hUHu⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) hUbImpl (1 : ℝ≥0)
  simp only [one_smul] at ho' hHuHo_2 hHuHo hPowEqHo hUHu
  have hKA : L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W IsIntegralSubgroupCondition) u' (E.spanUniv a mvPolynomialGt_2 X' ⊞₂ E.spanUniv (fun _ => s) naturalInProof_52 D) :=
    ho'.stepInProof (hHuHo_2 _ hSubmoduleMatrixEqBy) (hHuHo _ hNS hSubgroupAbcAndLogarithmic)
  have hTopIdentity_10 : L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W IsIntegralSubgroupCondition) u' (E.spanUniv c (fun _ => E.top) D'') := hHuHo _ hMatrixConditionIdentity_9 hSubmoduleMatrixIdentity_45
  have depInProof_135 : L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W IsIntegralSubgroupCondition) u'' (E.spanUniv c (fun _ => E.top) W) := hUHu _ hNB hSubmoduleMatrixEqBy_2
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ hZ1 (by omega : κ ≤ c₁ + c₂ + k + κ + 20)).trans hE.2.1)
  have hsh := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_15 E.ℛ (a := c) (X := D'') (X' := W) (Z := IsIntegralSubgroupCondition) hν (by omega)
    (fun i => initInProof_2 (hc i)) (fun i => (hc i).2.2.2.2) (fun i => (hc i).2.2.2.2) hUc coeffReverse
    (by rw [ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.H hZu]; exact hHZ) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => ∑ l, (G i l : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) (z l)) hiv
  have hASImpl := ArtinLSeries.LamDenseIsDenseLamData.matrixBound_56 E.S hQuantitativeIdentity hu' hu'' ho' hPowEqHo hKA hTopIdentity_10 depInProof_135 hsh
  have hnA : radius (E.spanUniv a mvPolynomialGt_2 X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m a mvPolynomialGt_2 X' hι ha hDInProof_2
  have hnS : radius (E.spanUniv (fun _ => s) naturalInProof_52 D) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m (fun _ => s) naturalInProof_52 D hι hs hDi
  have hnα : radius (E.spanUniv a mvPolynomialGt_2 X' ⊞₂ E.spanUniv (fun _ => s) naturalInProof_52 D) ≤ 2 * E.Z ^ (κ + 1) :=
    (ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.addBound_19 _ _).trans (by linarith)
  have he := RingHomSurjectiveValCastOfLtTheory.powBoundInProof_209 E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.valuePos.le (by positivity)
  have hm : radius (E.spanUniv a mvPolynomialGt_2 X' ⊞₂ E.spanUniv (fun _ => s) naturalInProof_52 D) * (E.sc.e * E.sc.T ^ 2) ≤
      2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos hZ0 k
    have heq : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ hZ0.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ hZ0.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 2 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.hZBound]
    calc 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [hASImpl, hm.trans hfin]

end IsGaloisNeZeroTheory_3

end ArtinLSeries.LocalResolutionData

end
