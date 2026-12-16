module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataStar
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.LeOfNotLtEvalAddMonoidHom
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
namespace ArtinLSeries.LocalResolutionData.HuUTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mvPolynomialIffMatrix : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : MeasurableBddAboveCarrier L) (a b : ν → MeasurableBddAboveCarrier L)
      (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (V : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 4))
      (T : ν → MixedSampleSpace → expIdentity E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.MatrixPosCardBitsData m a₁ (E.P ^ e * E.Υ ^ 2) → E.MatrixPosCardBitsData m a₀ (E.P ^ e * E.Υ ^ 4) → E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 4) →
      E.MatrixPosCardBitsData m s₀ (E.P ^ e * E.Υ ^ 2) → (∀ z, E.MatrixPosCardBitsData m (a z) (E.P ^ e)) → (∀ z, E.MatrixPosCardBitsData m (b z) (E.P ^ e)) →
      E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4) →
      IsUniformLocal (fun ω => (X ω, V ω, fun z => T z ω)) →
      conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a₁ _ X ⊞₂ E.ℛ.fractionRingAlgebraMap a₀ _ V ⊞₂ E.spanUniv a (fun _ => E.P ^ e) T))
               (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity V X) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T)) ≤
        conePairing (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a₁ _ X ⊞₂ E.ℛ.fractionRingAlgebraMap a₀ _ V ⊞₂ E.spanUniv a (fun _ => E.P ^ e) T))
          (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ V ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hN⟩ := ArtinLSeries.LocalResolutionData.powBoundInProof_42 (L := L) κ
  obtain ⟨c₂, hR⟩ := ArtinLSeries.LocalResolutionData.powBoundInProof_44 (L := L)
  obtain ⟨c₃, hW⟩ := ArtinLSeries.LocalResolutionData.mulLeSubmodule_3 (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + κ + 20, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X V T hν hr hreImpl ha₁ ha₀ hs₁ hs₀ ha hb hS0 hS2 mvPolynomialInProof_11 hU
  classical
  haveI := E.w.toExt.isDense
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ hZ1 (by omega : c₁ + c₂ + c₃ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + k + κ + 20 ≤ E.matrixInProof_11 := hE.1
  have initInProof_2 : ∀ {p : MeasurableBddAboveCarrier L} {qq : ℕ}, E.MatrixPosCardBitsData m p qq → lamInProof E.w E.sc E.matrixInProof_11 E.B m p :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.logBound, E.hMulLeB, hf.2.2.2.1⟩
  set submoduleZMod_30 : MixedSampleSpace → ν → expIdentity E.w.D (E.P ^ e) := fun ω z => T z ω with tendstoFilter_6
  have hPowLeQ_3 : IsUniformLocal (pairVariables X (pairVariables V submoduleZMod_30)) := hU
  have hUbImpl : IsUniformLocal (pairVariables X (pairVariables (E.coeffIdentity V X) submoduleZMod_30)) := ExportDependsOnTheory.submoduleIndep hU
    { toFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      invFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hXLeExp : IsUniformLocal X := ExportDependsOnTheory.submoduleSubmoduleHA hPowLeQ_3
  have hSubmoduleZModIdentity_24 : IsUniformLocal (pairVariables V submoduleZMod_30) := ExportDependsOnTheory.submoduleHASubmodule hPowLeQ_3
  have hOneIdentity_15 : IsUniformLocal V := ExportDependsOnTheory.submoduleSubmoduleHA hSubmoduleZModIdentity_24
  have hSubmoduleZModIdentity_22 : IsUniformLocal submoduleZMod_30 := ExportDependsOnTheory.submoduleHASubmodule hSubmoduleZModIdentity_24
  have hTi : ∀ z, IsUniformLocal (T z) := fun z => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := T)).1 hSubmoduleZModIdentity_22).1 z
  have hCoeffIdentityIdentity_6 : IsUniformLocal (pairVariables (E.coeffIdentity V X) submoduleZMod_30) := ExportDependsOnTheory.submoduleHASubmodule hUbImpl
  have hZModEqBy_8 : IsUniformLocal (E.coeffIdentity V X) := ExportDependsOnTheory.submoduleSubmoduleHA hCoeffIdentityIdentity_6
  have indepInProof_41 : IsUniformLocal (pairVariables X V) :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E := pairVariables X V) (E' := submoduleZMod_30) (ExportDependsOnTheory.submoduleIndep hU (Equiv.prodAssoc _ _ _).symm)
  have hEqInProof_39 : IsUniformLocal (pairVariables V X) := ExportDependsOnTheory.submoduleIndep indepInProof_41 (Equiv.prodComm _ _)
  have xMembership_2 : ∀ {p : MeasurableBddAboveCarrier L}, E.MatrixPosCardBitsData m p (E.P ^ e * E.Υ ^ 2) → ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer X (E.ℛ.fractionRingAlgebraMap p _ X) :=
    fun hf => E.ℛ.fix X (initInProof_2 hf) hf.2.2.2.2 hXLeExp
  have fVImpl : ∀ {p : MeasurableBddAboveCarrier L}, E.MatrixPosCardBitsData m p (E.P ^ e * E.Υ ^ 4) → ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (pairVariables V submoduleZMod_30) (E.ℛ.fractionRingAlgebraMap p _ V) :=
    fun hf => (E.ℛ.fix V (initInProof_2 hf) hf.2.2.2.2 hOneIdentity_15).mono (fun o o' h => congrArg Prod.fst h)
  have nV : ∀ {p : MeasurableBddAboveCarrier L}, E.MatrixPosCardBitsData m p (E.P ^ e * E.Υ ^ 4) → IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap p _ V) :=
    fun hf => E.ℛ.topInProof_2 V (initInProof_2 hf) hf.2.2.2.2 hOneIdentity_15
  have hHo_6 : ∀ {p : MeasurableBddAboveCarrier L}, E.MatrixPosCardBitsData m p (E.P ^ e * E.Υ ^ 4) →
      ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (pairVariables (E.coeffIdentity V X) submoduleZMod_30) (E.ℛ.fractionRingAlgebraMap p _ (E.coeffIdentity V X)) :=
    fun hf => (E.ℛ.fix (E.coeffIdentity V X) (initInProof_2 hf) hf.2.2.2.2 hZModEqBy_8).mono (fun o o' h => congrArg Prod.fst h)
  have hMatrixConditionIdentity_8 : ∀ {p : MeasurableBddAboveCarrier L}, E.MatrixPosCardBitsData m p (E.P ^ e * E.Υ ^ 4) → IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap p _ (E.coeffIdentity V X)) :=
    fun hf => E.ℛ.topInProof_2 (E.coeffIdentity V X) (initInProof_2 hf) hf.2.2.2.2 hZModEqBy_8
  have hHo_4 : ∀ {c : ν → MeasurableBddAboveCarrier L}, (∀ z, E.MatrixPosCardBitsData m (c z) (E.P ^ e)) →
      ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (pairVariables V submoduleZMod_30) (E.spanUniv c (fun _ => E.P ^ e) T) :=
    fun hc => ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun z _ =>
      (E.ℛ.fix (T z) (initInProof_2 (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have hHo_3 : ∀ {c : ν → MeasurableBddAboveCarrier L}, (∀ z, E.MatrixPosCardBitsData m (c z) (E.P ^ e)) →
      ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (pairVariables (E.coeffIdentity V X) submoduleZMod_30) (E.spanUniv c (fun _ => E.P ^ e) T) :=
    fun hc => ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun z _ =>
      (E.ℛ.fix (T z) (initInProof_2 (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have hMatrixConditionIdentity_5 : ∀ {c : ν → MeasurableBddAboveCarrier L}, (∀ z, E.MatrixPosCardBitsData m (c z) (E.P ^ e)) → IsPolarToInvariants (E.spanUniv c (fun _ => E.P ^ e) T) :=
    fun hc => ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.matrixConditionSpan_3 E.w _ fun z _ =>
      E.ℛ.topInProof_2 (T z) (initInProof_2 (hc z)) (hc z).2.2.2.2 (hTi z)
  have hQuantitativeIdentity : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (entropyFiltration E.w.W X) := ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 hXLeExp.1
  obtain ⟨u', hu', ho', hHuHo_2, hHuHo⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) hPowLeQ_3 (1 : ℝ≥0)
  obtain ⟨u'', hu'', hPowEqHo, hUHu_3, hUHu⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) hUbImpl (1 : ℝ≥0)
  simp only [one_smul] at ho' hHuHo_2 hHuHo hPowEqHo hUHu_3 hUHu
  have powEqMul := hUHu _ (hMatrixConditionIdentity_8 hs₁) (hHo_6 hs₁)
  have powEqMul_2 := hUHu_3 _ (xMembership_2 hs₀)
  have mulIdentity_70 := hUHu _ (hMatrixConditionIdentity_5 hb) (hHo_3 hb)
  have hTsubTsubEqMin := hHuHo _ (nV hs₁) (fVImpl hs₁)
  have commRingCatOfHom := hHuHo_2 _ (xMembership_2 hs₀)
  have hHo_5 := hHuHo _ (hMatrixConditionIdentity_5 hb) (hHo_4 hb)
  have hHoIdentity_2 := ho'.stepInProof (ho'.stepInProof (hHuHo_2 _ (xMembership_2 ha₁)) (hHuHo _ (nV ha₀) (fVImpl ha₀))) (hHuHo _ (hMatrixConditionIdentity_5 ha) (hHo_4 ha))
  have logInProof_169 := hPowEqHo.stepInProof (hPowEqHo.stepInProof powEqMul powEqMul_2) mulIdentity_70
  have hHoIdentity_3 := ho'.stepInProof (ho'.stepInProof hTsubTsubEqMin commRingCatOfHom) hHo_5
  have hqqImpl : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    have hOneBound_29 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne E.Υ)
    calc E.P ^ e * E.Υ ^ 2 * E.Υ = E.P ^ e * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ e * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hOneBound_29 (by norm_num))
  have hw1 := (hW E (hE.mono (by omega)) r (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) V X hEqInProof_39 hqqImpl).1
  have hInrGt_2 : eventProbability (fun o => E.w.submoduleInProof_5 1 (E.coeffIdentity V X) o ≠ 1 * E.w.submoduleInProof_5 1 V o + lieLeNorm (E.w.linearIndependentMemSubmodule 1) (X o)) ≤
      E.sc.τ / 8 := by
    have e0 : (fun o => E.w.submoduleInProof_5 1 (E.coeffIdentity V X) o ≠ 1 * E.w.submoduleInProof_5 1 V o + lieLeNorm (E.w.linearIndependentMemSubmodule 1) (X o)) =
        fun o => E.w.submoduleInProof_5 1 (E.coeffIdentity V X) o ≠ E.w.submoduleInProof_5 1 V o + E.w.submoduleInProof_5 1 X o := by
      funext o
      rw [one_mul]
    rw [e0]
    refine hw1.trans ?_
    have hτ : 0 ≤ E.sc.τ := E.sc.valuePos_2.le
    linarith
  have hH : H X ≤ E.sc.T ^ 2 := by
    rw [ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.H hXLeExp, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := hs₀.2.2.2.2.2
    have coefficientNormInProof : 1 ≤ E.sc.T := le_trans hZ1 hZT
    nlinarith
  have hd0Impl := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLeMul_9 E.ℛ (by omega) (initInProof_2 hs₁) hs₁.2.2.2.2 hs₁.2.2.2.2 hEqInProof_39 hZModEqBy_8 hH 1
    (Or.inl rfl) (fun x => lieLeNorm (E.w.linearIndependentMemSubmodule 1) x) hInrGt_2
  have e₁ : (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity V X) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T) ⊞₂ entropyFiltration E.w.W X =
      E.spanUniv b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity V X) ⊞₂ entropyFiltration E.w.W X)) := by
    rw [boxMidIdentityEq (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity V X) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ X), hPowEqHo.elimShiftEq mulIdentity_70 (hPowEqHo.stepInProof powEqMul powEqMul_2),
      boxMidIdentityEq (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity V X)), hPowEqHo.elimShiftEq powEqMul_2 powEqMul]
  have e₂ : (E.ℛ.fractionRingAlgebraMap s₁ _ V ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T) ⊞₂ entropyFiltration E.w.W X =
      E.spanUniv b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ (E.ℛ.fractionRingAlgebraMap s₁ _ V ⊞₂ entropyFiltration E.w.W X)) := by
    rw [boxMidIdentityEq (E.ℛ.fractionRingAlgebraMap s₁ _ V ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ X), ho'.elimShiftEq hHo_5 (ho'.stepInProof hTsubTsubEqMin commRingCatOfHom),
      boxMidIdentityEq (E.ℛ.fractionRingAlgebraMap s₁ _ V), ho'.elimShiftEq commRingCatOfHom hTsubTsubEqMin]
  have hd : dist ((E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity V X) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T) ⊞₂ entropyFiltration E.w.W X)
      ((E.ℛ.fractionRingAlgebraMap s₁ _ V ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ E.spanUniv b (fun _ => E.P ^ e) T) ⊞₂ entropyFiltration E.w.W X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    rw [e₁, e₂]
    have h1 := distBound (E.spanUniv b (fun _ => E.P ^ e) T) (E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity V X) ⊞₂ entropyFiltration E.w.W X))
      (E.spanUniv b (fun _ => E.P ^ e) T) (E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂ (E.ℛ.fractionRingAlgebraMap s₁ _ V ⊞₂ entropyFiltration E.w.W X))
    have h2 := distBound (E.ℛ.fractionRingAlgebraMap s₀ _ X) (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity V X) ⊞₂ entropyFiltration E.w.W X) (E.ℛ.fractionRingAlgebraMap s₀ _ X)
      (E.ℛ.fractionRingAlgebraMap s₁ _ V ⊞₂ entropyFiltration E.w.W X)
    simp only [dist_self, zero_add] at h1 h2
    linarith
  have hASImpl := ArtinLSeries.LamDenseIsDenseLamData.matrixBound_56 E.S hQuantitativeIdentity hu' hu'' ho' hPowEqHo hHoIdentity_2 hHoIdentity_3 logInProof_169 hd
  have hr1 : ∀ {p : MeasurableBddAboveCarrier L} {qq : ℕ} [NeZero qq] (Y : MixedSampleSpace → expIdentity E.w.D qq), E.MatrixPosCardBitsData m p qq → IsUniformLocal Y →
      radius (E.ℛ.fractionRingAlgebraMap p qq Y) ≤ E.Z := by
    intro p qq _ Y hf hY
    have h := hR E (hE.mono (by omega)) m qq p Y hf hY
    exact (pow_le_pow_iff_left₀ (valueNonneg _) hZ0.le two_ne_zero).1 h
  have hSpanUnivIdentity_9 : radius (E.spanUniv a (fun _ => E.P ^ e) T) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m a (fun _ => E.P ^ e) T hν ha hTi
  have hPowEqLeTrans_11 : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ hZ1 (by omega)
  have hnα : radius (E.ℛ.fractionRingAlgebraMap a₁ _ X ⊞₂ E.ℛ.fractionRingAlgebraMap a₀ _ V ⊞₂ E.spanUniv a (fun _ => E.P ^ e) T) ≤ 3 * E.Z ^ (κ + 1) := by
    have h1 := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.addBound_19 (E.ℛ.fractionRingAlgebraMap a₁ _ X ⊞₂ E.ℛ.fractionRingAlgebraMap a₀ _ V) (E.spanUniv a (fun _ => E.P ^ e) T)
    have h2 := ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.addBound_19 (E.ℛ.fractionRingAlgebraMap a₁ _ X) (E.ℛ.fractionRingAlgebraMap a₀ _ V)
    have h3 := hr1 X ha₁ hXLeExp
    have h4 := hr1 V ha₀ hOneIdentity_15
    linarith
  have he := RingHomSurjectiveValCastOfLtTheory.powBoundInProof_209 E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.valuePos.le (by positivity)
  have hm : radius (E.ℛ.fractionRingAlgebraMap a₁ _ X ⊞₂ E.ℛ.fractionRingAlgebraMap a₀ _ V ⊞₂ E.spanUniv a (fun _ => E.P ^ e) T) * (E.sc.e * E.sc.T ^ 2) ≤
      3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos hZ0 k
    have heq : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ hZ0.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ hZ0.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 3 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.hZBound]
    calc 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [hASImpl, hm.trans hfin]

end ArtinLSeries.LocalResolutionData.HuUTheory

end
