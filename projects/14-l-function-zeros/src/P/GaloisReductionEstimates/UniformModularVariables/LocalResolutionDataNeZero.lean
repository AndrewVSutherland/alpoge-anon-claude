module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MatrixLeSum
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.UniformModularVariables.SpanUnivIdentity
public import P.GaloisPrimeEstimates.WitnessContexts.MemToListToNNReal
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Both
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataNeZero_14 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → MeasurableBddAboveCarrier L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : MixedSampleSpace → Γ) (s : ℝ≥0),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → Real.log (Fintype.card Γ) ≤ E.Z ^ κ → s ≤ 1 →
      (∀ i, E.MatrixPosCardBitsData m (b i) (q i)) → (∀ i, E.MatrixPosCardBitsData m (c i) (q i)) → (∀ i, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → IsUniformLocal (fun ω => ((fun i => X i ω), V ω)) →
      conePairing (E.S.polynomialIdentity (E.spanUniv b q X ⊞₂ entropyFiltration E.w.W V)) (E.S.polynomialIdentity (E.spanUniv c q X ⊞₂ s • entropyFiltration E.w.W V)) ≤
        ∑ i, rangeIoi_6 m (c i) + s * Real.log (Fintype.card Γ) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hmono⟩ := matrixLeSum_3 (L := L) κ k
  refine ⟨k', c, ?_⟩
  intro E hE ι _ _ m r b c' q _ X Γ _ V s hι hr hmonoInProof_7 _hs hb hc flagInProof hCardBound_12 htop hU
  classical
  set submoduleZModEqCol : MixedSampleSpace → ∀ i, expIdentity E.w.D (q i) := fun o i => X i o with algebraicClosureInProof_18
  set A := E.spanUniv b q X with hA
  set C := E.spanUniv c' q X with hC
  set F := entropyFiltration E.w.W V with hF
  have hJImpl : E.LocalResolutionDataCondition X := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA hU
  have hmainImpl := hmono E hE m r b c' q X hι hr hb hc flagInProof hCardBound_12 htop hJImpl
  have hIntermediateFieldIdentity := ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.submoduleHA hU
  have overIndep_2 := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.pEqZero hU
  have hLocIdentity_9 : ArithmeticProofFramework.ResidueGeometry.Loc V := (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleHASubmodule hU).1
  have singleInProof_50 : ∀ i, IsUniformLocal (X i) := fun i => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := X)).1 hJImpl).1 i
  have initInProof_2 : ∀ {a : MeasurableBddAboveCarrier L} {qq : ℕ}, E.MatrixPosCardBitsData m a qq → lamInProof E.w E.sc E.matrixInProof_11 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.logBound, E.hMulLeB, hf.2.2.2.1⟩
  have hSubmoduleMatrixEqBy : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer submoduleZModEqCol A := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun i _ =>
    (E.ℛ.fix (X i) (initInProof_2 (hb i)) (hb i).2.2.2.2 (singleInProof_50 i)).mono (fun o o' h => congrFun h i)
  have hAddIdentity_101 : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer submoduleZModEqCol C := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun i _ =>
    (E.ℛ.fix (X i) (initInProof_2 (hc i)) (hc i).2.2.2.2 (singleInProof_50 i)).mono (fun o o' h => congrFun h i)
  have hNoetherian : IsPolarToInvariants A := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.matrixConditionSpan_3 E.w _ fun i _ =>
    E.ℛ.topInProof_2 (X i) (initInProof_2 (hb i)) (hb i).2.2.2.2 (singleInProof_50 i)
  have hNCImpl : IsPolarToInvariants C := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.matrixConditionSpan_3 E.w _ fun i _ =>
    E.ℛ.topInProof_2 (X i) (initInProof_2 (hc i)) (hc i).2.2.2.2 (singleInProof_50 i)
  have hSubmoduleMatrixIdentity : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer V F := ArithmeticProofFramework.ResidueGeometry.submoduleMatrix_3 hLocIdentity_9
  have hQuantitativeIdentity : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData F := ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 hLocIdentity_9
  have linkInProof_3 : IsPolarToInvariants F := hQuantitativeIdentity.topInProof_2
  have hQuantitativeEqSmul : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (s • F) := hQuantitativeIdentity.smul s
  obtain ⟨u1, hu1, hPrimrecSuccIdentity, hArtinLSeries_4, hArtinLSeries_7⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) hIntermediateFieldIdentity (1 : ℝ≥0)
  obtain ⟨primrecGtUnpair, hu2, hPrimrecSuccIdentity_2, hArtinLSeries_6, hArtinLSeries_5⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) hIntermediateFieldIdentity s
  simp only [one_smul] at hPrimrecSuccIdentity hArtinLSeries_4 hArtinLSeries_7
  have hHNoetherianIdentity_2 : L2Filtration.PairingsCancelOnSteps F u1 A := hArtinLSeries_7 A hNoetherian hSubmoduleMatrixEqBy
  have hHmono_11 : L2Filtration.PairingsCancelOnSteps F u1 C := hArtinLSeries_7 C hNCImpl hAddIdentity_101
  have hSmulStepIdentity : L2Filtration.PairingsCancelOnSteps F u1 (s • F) := hPrimrecSuccIdentity.smulStep hPrimrecSuccIdentity.constSmul s
  have hHNoetherianIdentity : L2Filtration.PairingsCancelOnSteps (s • F) primrecGtUnpair A := hArtinLSeries_5 A hNoetherian hSubmoduleMatrixEqBy
  have hHmono_14 : L2Filtration.PairingsCancelOnSteps (s • F) primrecGtUnpair C := hArtinLSeries_5 C hNCImpl hAddIdentity_101
  have hHmono_8 : L2Filtration.PairingsCancelOnSteps (s • F) primrecGtUnpair F := hArtinLSeries_6 F hSubmoduleMatrixIdentity
  have hArtinLSeriesIdentity_10 := ArtinLSeries.LamDenseIsDenseLamData.resEqMatrix E.S hQuantitativeIdentity hu1 hPrimrecSuccIdentity hHNoetherianIdentity_2
  have hArtinLSeriesIdentity_25 := ArtinLSeries.LamDenseIsDenseLamData.resEqMatrix E.S hQuantitativeIdentity hu1 hPrimrecSuccIdentity hHmono_11
  have hArtinLSeriesIdentity_22 := ArtinLSeries.LamDenseIsDenseLamData.resEqMatrix E.S hQuantitativeIdentity hu1 hPrimrecSuccIdentity hSmulStepIdentity
  have hArtinLSeriesIdentity_14 := ArtinLSeries.LamDenseIsDenseLamData.resEqMatrix E.S hQuantitativeEqSmul hu2 hPrimrecSuccIdentity_2 hHNoetherianIdentity
  have hArtinLSeriesIdentity_17 := ArtinLSeries.LamDenseIsDenseLamData.resEqMatrix E.S hQuantitativeEqSmul hu2 hPrimrecSuccIdentity_2 hHmono_14
  have hArtinLSeriesIdentity_15 := ArtinLSeries.LamDenseIsDenseLamData.resEqMatrix E.S hQuantitativeEqSmul hu2 hPrimrecSuccIdentity_2 hHmono_8
  have hO1 := ArtinLSeries.LamDenseIsDenseLamData.polynomialIdentity_12 E.S hQuantitativeIdentity hu1 hPrimrecSuccIdentity
  have hO2 := ArtinLSeries.LamDenseIsDenseLamData.polynomialIdentity_12 E.S hQuantitativeEqSmul hu2 hPrimrecSuccIdentity_2
  have hz : ∀ {Y : E.w.W.M.F}, ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer submoduleZModEqCol Y → IsPolarToInvariants Y → conePairing Y F = 0 := by
    intro Y hY hTraceIdentity
    have h2 := ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory.matrixIdentity_182 E.w.toSubmoduleMaskElimMaskData overIndep_2 (a := Y) (a' := 0) (b := 0) (b' := F)
      ⟨hY, hTraceIdentity⟩ (ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory.zeroMembership E.w.toSubmoduleMaskElimMaskData submoduleZModEqCol)
      (ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory.zeroMembership E.w.toSubmoduleMaskElimMaskData V) ⟨hSubmoduleMatrixIdentity, linkInProof_3⟩
    simpa using h2
  have hH : radius F ^ 2 = Real.log (Fintype.card Γ) := by
    rw [ArithmeticProofFramework.ResidueGeometry.radius_sq_entropyFiltration_eq_entropy hLocIdentity_9, ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.H (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleHASubmodule hU)]
  have isAdicCompleteIdeal_2 : conePairing (E.S.polynomialIdentity C) (E.S.polynomialIdentity F) = 0 := by rw [hArtinLSeriesIdentity_25.2.1]; exact hz hAddIdentity_101 hNCImpl
  have cBImpl : conePairing (E.S.polynomialIdentity A) (E.S.polynomialIdentity (s • F)) = 0 := by
    rw [hArtinLSeriesIdentity_14.2.1, RadialMetricAction.matrixIdentity_2, hz hSubmoduleMatrixEqBy hNoetherian, mul_zero]
  have continuousGtFderiv : conePairing (E.S.polynomialIdentity F) (E.S.polynomialIdentity (s • F)) = s * Real.log (Fintype.card Γ) := by
    rw [hArtinLSeriesIdentity_15.2.1, RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixEqPow, hH]
  have e1 : conePairing (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity F) (E.S.polynomialIdentity C ⊞₂ E.S.polynomialIdentity (s • F)) =
      conePairing (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity F) (E.S.polynomialIdentity C) + conePairing (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity F) (E.S.polynomialIdentity (s • F)) :=
    hO2.matrixBound hArtinLSeriesIdentity_17.1 (hO2.stepInProof hArtinLSeriesIdentity_14.1 hArtinLSeriesIdentity_15.1)
  have e2 : conePairing (E.S.polynomialIdentity C) (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity F) = conePairing (E.S.polynomialIdentity C) (E.S.polynomialIdentity A) + conePairing (E.S.polynomialIdentity C) (E.S.polynomialIdentity F) :=
    hO1.matrixBound hArtinLSeriesIdentity_10.1 hArtinLSeriesIdentity_25.1
  have e3Impl : conePairing (E.S.polynomialIdentity (s • F)) (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity F) =
      conePairing (E.S.polynomialIdentity (s • F)) (E.S.polynomialIdentity A) + conePairing (E.S.polynomialIdentity (s • F)) (E.S.polynomialIdentity F) :=
    hO1.matrixBound hArtinLSeriesIdentity_10.1 hArtinLSeriesIdentity_22.1
  rw [hArtinLSeriesIdentity_10.2.2, hArtinLSeriesIdentity_17.2.2, e1, RadialMetricAction.matrixIdentity (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity F) (E.S.polynomialIdentity C), e2,
    RadialMetricAction.matrixIdentity (E.S.polynomialIdentity A ⊞₂ E.S.polynomialIdentity F) (E.S.polynomialIdentity (s • F)), e3Impl, RadialMetricAction.matrixIdentity (E.S.polynomialIdentity C) (E.S.polynomialIdentity A),
    RadialMetricAction.matrixIdentity (E.S.polynomialIdentity (s • F)) (E.S.polynomialIdentity A), RadialMetricAction.matrixIdentity (E.S.polynomialIdentity (s • F)) (E.S.polynomialIdentity F), isAdicCompleteIdeal_2, cBImpl, continuousGtFderiv]
  linarith

end ArtinLSeries.LocalResolutionData

end
