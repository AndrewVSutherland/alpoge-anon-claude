module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.CoeffIdentityGt
public import P.GaloisResidueFamilies.DepthFamilyDistances.MatrixLePow
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.UniformModularVariables.SpanUnivIdentity
public import P.GaloisReductionEstimates.LiftingModels.ExistsValuationSubringNeZero
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Both
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.InvAntiMulInvTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataSubmodule_5 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : MeasurableBddAboveCarrier L) (b : ι → MeasurableBddAboveCarrier L)
      (X : MixedSampleSpace → expIdentity E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : MixedSampleSpace → expIdentity E.w.D (E.P ^ e))
      (H : MixedSampleSpace → expIdentity E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.MatrixPosCardBitsData m s₀ (E.P ^ e) → E.MatrixPosCardBitsData m s₀ (E.P ^ e * E.Υ ^ 2) → E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.MatrixPosCardBitsData m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.MatrixPosCardBitsData m (b z) (E.P ^ e)) →
      E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₀ → E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (b z)) →
      E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m r (E.P ^ e * E.Υ ^ 4) →
      IsUniformLocal (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      |conePairing (E.S.repEqZero X) (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap s₁ _ (E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.fractionRingAlgebraMap s₀ _ X ⊞₂
        E.spanUniv b (fun _ => E.P ^ e) T)) - rangeIoi_6 m s₀| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  refine ⟨0, k + 2, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T _hι _hr hreImpl _hs fixInProof_6 hf₀ _hf₁ hf₁ hfb _hr₀ fixInProof_7 fixInProof_8 fixInProof_10 fixInProof_9 hU
  classical
  have hU2Impl := RingHomSurjectiveAddMulDivLeftTheory.coeffIdentityGt E r e X Y H T hreImpl hU
  set W := E.coeffIdentity (E.submoduleExpIdentity_3 r Y H (E.P ^ e * E.Υ ^ 4)) X with hW
  set A₁ := E.ℛ.fractionRingAlgebraMap s₁ _ W with hA₁
  set A₀ := E.ℛ.fractionRingAlgebraMap s₀ _ X with hA₀
  set A₂ := E.spanUniv b (fun _ => E.P ^ e) T with hA₂
  set F := entropyFiltration E.w.W X with hF
  have evalInProof_31 : IsUniformLocal X := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA hU2Impl
  have hVU := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleHASubmodule hU2Impl
  have hWU : IsUniformLocal W := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun ω z => T z ω) hVU
  have hTU : IsUniformLocal (fun ω z => T z ω) := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleHASubmodule (E := W) hVU
  have hTi : ∀ z, IsUniformLocal (T z) := fun z => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := T)).1 hTU).1 z
  have initInProof_2 : ∀ {a : MeasurableBddAboveCarrier L} {qq : ℕ}, E.MatrixPosCardBitsData m a qq → lamInProof E.w E.sc E.matrixInProof_11 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.logBound, E.hMulLeB, hf.2.2.2.1⟩
  have hSubmoduleMatrixEqFam_3 : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer X A₀ := E.ℛ.fix X (initInProof_2 hf₀) hf₀.2.2.2.2 evalInProof_31
  have hN₀ : IsPolarToInvariants A₀ := E.ℛ.topInProof_2 X (initInProof_2 hf₀) hf₀.2.2.2.2 evalInProof_31
  have hAffineSpaceULift : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (fun ω => (W ω, fun z => T z ω)) A₁ :=
    (E.ℛ.fix W (initInProof_2 hf₁) hf₁.2.2.2.2 hWU).mono (fun o o' h => congrArg Prod.fst h)
  have hN₁ : IsPolarToInvariants A₁ := E.ℛ.topInProof_2 W (initInProof_2 hf₁) hf₁.2.2.2.2 hWU
  have hAffineSpaceULift_2 : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (fun ω => (W ω, fun z => T z ω)) A₂ :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory.submoduleMatrixGtSpan E.w _ fun i _ =>
      (E.ℛ.fix (T i) (initInProof_2 (hfb i)) (hfb i).2.2.2.2 (hTi i)).mono
        (fun o o' h => congrFun (congrArg Prod.snd h) i)
  have hN₂ : IsPolarToInvariants A₂ := ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory.matrixConditionSpan E.w _ fun i _ =>
    E.ℛ.topInProof_2 (T i) (initInProof_2 (hfb i)) (hfb i).2.2.2.2 (hTi i)
  have hLocIdentity_7 : ArithmeticProofFramework.ResidueGeometry.Loc X := evalInProof_31.1
  have hSubmoduleMatrixIdentity : ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer X F := ArithmeticProofFramework.ResidueGeometry.submoduleMatrix_3 hLocIdentity_7
  have hQuantitativeIdentity : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData F := ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 hLocIdentity_7
  have linkInProof_3 : IsPolarToInvariants F := hQuantitativeIdentity.topInProof_2
  obtain ⟨u₁, hu₁, ho₁, realInProof_48, hGenEqValuationLeOneIff⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) hU2Impl (1 : ℝ≥0)
  simp only [one_smul] at ho₁ realInProof_48 hGenEqValuationLeOneIff
  have hK₀ : L2Filtration.PairingsCancelOnSteps F u₁ A₀ := realInProof_48 A₀ hSubmoduleMatrixEqFam_3
  have hK₁ : L2Filtration.PairingsCancelOnSteps F u₁ A₁ := hGenEqValuationLeOneIff A₁ hN₁ hAffineSpaceULift
  have hK₂ : L2Filtration.PairingsCancelOnSteps F u₁ A₂ := hGenEqValuationLeOneIff A₂ hN₂ hAffineSpaceULift_2
  have hStepIdentity_11 : L2Filtration.PairingsCancelOnSteps F u₁ (A₁ ⊞₂ A₀) := ho₁.stepInProof hK₁ hK₀
  have logInProof_169 : L2Filtration.PairingsCancelOnSteps F u₁ (A₁ ⊞₂ A₀ ⊞₂ A₂) := ho₁.stepInProof hStepIdentity_11 hK₂
  have R := ArtinLSeries.LamDenseIsDenseLamData.resEqMatrix E.S hQuantitativeIdentity hu₁ ho₁ logInProof_169
  have overIndep_2 := (ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.pEqZero hU2Impl).symm
  have hz : ∀ {y : E.w.W.M.F}, ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (fun ω => (W ω, fun z => T z ω)) y → IsPolarToInvariants y → conePairing y F = 0 := by
    intro y hy minpolyInProof_4
    have h2 := ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory.matrixIdentity_182 E.w.toSubmoduleMaskElimMaskData overIndep_2 (a := y) (a' := 0) (b := 0) (b' := F)
      ⟨hy, minpolyInProof_4⟩ (ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory.zeroMembership E.w.toSubmoduleMaskElimMaskData _) (ZeroFreeHalfPlane.Field.QuantitativeImpl.ProdUniqueHunivTheory.zeroMembership E.w.toSubmoduleMaskElimMaskData X)
      ⟨hSubmoduleMatrixIdentity, linkInProof_3⟩
    simpa using h2
  have key : conePairing (E.S.repEqZero X) (E.S.polynomialIdentity (A₁ ⊞₂ A₀ ⊞₂ A₂)) = conePairing A₀ F := by
    change conePairing (E.S.polynomialIdentity F) (E.S.polynomialIdentity (A₁ ⊞₂ A₀ ⊞₂ A₂)) = _
    rw [RadialMetricAction.matrixIdentity (E.S.polynomialIdentity F), R.2.1, RadialMetricAction.matrixIdentity _ F, ho₁.matrixIdentity_15 hStepIdentity_11 hK₂,
      ho₁.matrixIdentity_15 hK₁ hK₀, RadialMetricAction.matrixIdentity F A₁, hz hAffineSpaceULift hN₁, RadialMetricAction.matrixIdentity F A₂, hz hAffineSpaceULift_2 hN₂,
      RadialMetricAction.matrixIdentity F A₀]
    ring
  have hm := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.MulSelfLtMulSelfPropDecidableTheory.matrixHsupp E.ℛ (by have := hE.1; omega)
    (by have := hE.1; omega) (initInProof_2 hf₀) hf₀.2.2.2.2 evalInProof_31
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hZ1 (by omega : k + 2 ≠ 0)) hE.2.1
  have hLtOfLtOfLeIdentity : 0 < E.sc.T := by linarith
  have hpowImpl : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof hE.1
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.logBound.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hpowImpl) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hZT k)
  rw [key]
  exact le_trans hm hbound

end ArtinLSeries.LocalResolutionData.InvAntiMulInvTheory

end
