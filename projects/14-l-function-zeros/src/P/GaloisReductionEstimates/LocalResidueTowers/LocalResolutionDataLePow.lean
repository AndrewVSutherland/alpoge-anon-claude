module

public import P.GaloisReductionEstimates.LocalResidueTowers.TopLeToNNReal
public import P.GaloisPrimeEstimates.WitnessContexts.MemToListToNNReal
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataLePow_2 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b F.EffectiveFormInjectiveCondition (E.S.isUnitIffEval F.univErase_2) ≤ E.S.b F.EffectiveFormInjectiveCondition (E.S.isUnitIffEval (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _
  haveI : E.w.W.IsDense := E.w.isDense
  have hU := F.X.valuationIdentity_2
  have hPrimrecSuccEqZero_3 : IsUniformLocal F.X.submoduleExpIdentity_2 :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA (E := F.X.submoduleExpIdentity_2) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hR : IsUniformLocal fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleHASubmodule (E := F.X.submoduleExpIdentity_2) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hV : IsUniformLocal F.X.V :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω)) hR
  have hIR : ArithmeticProofFramework.ResidueGeometry.Indep F.X.submoduleExpIdentity_2 fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    (indepIff.mp hU).2.2
  have hI : ArithmeticProofFramework.ResidueGeometry.Indep F.X.submoduleExpIdentity_2 F.X.V :=
    hIR.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have hHu : IsUniformLocal (pairVariables F.X.V F.X.submoduleExpIdentity_2) :=
    indepIff.mpr ⟨hV, hPrimrecSuccEqZero_3, hI.symm⟩
  have initInProof_2 : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (E.coneAckMembershipNe F.v) :=
    ⟨F.topLe_3.1, F.topLe_3.2.1, E.g, E.logBound, E.hMulLeB, F.topLe_3.2.2.2.1⟩
  have hMatrixConditionEqTop_10 : IsPolarToInvariants F.EffectiveFormInjectiveCondition := E.ℛ.topInProof_2 F.X.submoduleExpIdentity_2 initInProof_2 F.topLe_3.2.2.2.2 hPrimrecSuccEqZero_3
  have hbasisInProof_2 : IsFixedByStabilizer F.X.submoduleExpIdentity_2 F.EffectiveFormInjectiveCondition := E.ℛ.fix F.X.submoduleExpIdentity_2 initInProof_2 F.topLe_3.2.2.2.2 hPrimrecSuccEqZero_3
  have hres : ∀ j : ℕ, IsDeterminedBy (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2) F.X.submoduleExpIdentity_2 := by
    intro j o o' h
    exact congrArg (fun x : expIdentity E.w.D F.S.Ω =>
      expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ (j + 1)) (E.w.submoduleInProof_5 1 (fun _ => x) o)) h
  have hLocIdentity_40 : ∀ j : ℕ, Loc (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2) := fun j => hPrimrecSuccEqZero_3.1.rootSharpMordellConjecture (hres j)
  have hMatrixConditionIdentity_14 : IsPolarToInvariants (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.matrixConditionSpan_3 E.w _ fun j _ =>
      ((ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 (h := E.w.toSubmoduleMaskElimMaskData) (hLocIdentity_40 j)).smul _).topInProof_2
  have hSubmoduleMatrixIdentity_44 : IsFixedByStabilizer F.X.submoduleExpIdentity_2 (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.WeightsMapCongrLeftTheory.submoduleMatrixSpan E.w _ fun j _ =>
      ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.submoduleMatrix_7 ((submoduleMatrix_3 (hLocIdentity_40 j)).mono (hres j)) _
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  have hu : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (t • entropyFiltration E.w.W F.X.V) :=
    (ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 (h := E.w.toSubmoduleMaskElimMaskData) hV.1).smul t
  obtain ⟨u', hu', ihInProof_2, -, hkN⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) hHu t
  have key := E.S.matrixBound_7 hu hu' ihInProof_2 (hkN _ hMatrixConditionIdentity_14 hSubmoduleMatrixIdentity_44) (hkN _ hMatrixConditionEqTop_10 hbasisInProof_2) hMatrixConditionIdentity_14.eNNRealLeBall hMatrixConditionEqTop_10.eNNRealLeBall
  have hip : conePairing F.EffectiveFormInjectiveCondition (t • entropyFiltration E.w.W F.X.V) = 0 := by
    rw [matrixIdentity_2, (matrixIdentity_19 hI hbasisInProof_2).2, mul_zero]
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hZBound
    exact mul_nonneg E.g.hValuePos.le (inv_nonneg.mpr (pow_pos hZ0 k).le)
  show E.S.b F.EffectiveFormInjectiveCondition (E.S.isUnitIffEval (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2 ⊞₂ t • entropyFiltration E.w.W F.X.V)) ≤ _
  rw [key, hip]
  linarith

end ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory

end
