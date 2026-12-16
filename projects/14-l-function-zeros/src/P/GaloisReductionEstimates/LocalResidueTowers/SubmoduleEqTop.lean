module

public import P.GaloisReductionEstimates.LocalResidueTowers.TopLeToNNReal
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory.HuLocTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleEqTop (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
    ∀ u' : E.w.W.M.F, QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData u' → L2Filtration.IsOpposite (entropyFiltration E.w.W F.X.V) u' →
      (∀ y : E.w.W.M.F, IsFixedByStabilizer F.X.V y → L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W F.X.V) u' y) →
      (∀ y : E.w.W.M.F, IsPolarToInvariants y → IsFixedByStabilizer F.X.submoduleExpIdentity_2 y → L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W F.X.V) u' y) →
      E.S.b (F.EffectiveFormInjectiveCondition ⊞₂ entropyFiltration E.w.W F.X.V) (E.S.isUnitIffEval F.univErase_2) + E.S.b u' (E.S.isUnitIffEval F.univErase_2) ≤
        E.S.b F.EffectiveFormInjectiveCondition (E.S.isUnitIffEval F.univErase_2) + E.g.β * (E.Z ^ k)⁻¹ / 2 := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _ u' hu' hO _ hPrimrecSuccEqZero_3
  have := E.w.isDense
  have hLocIdentity_9 : Loc F.X.V := F.X.valuationIdentity_2.1.comp (fun t => t.2.1)
  have hFV : QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (entropyFiltration E.w.W F.X.V) := ⟨_, setoidKer hLocIdentity_9, rfl⟩
  have hValuationIdentityIdentity_52 : IsUniformLocal F.X.submoduleExpIdentity_2 := ExportDependsOnTheory.submoduleSubmoduleHA F.X.valuationIdentity_2
  have hSubalgebraIdentity_5 := F.topLe_3
  have initInProof_2 : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (E.coneAckMembershipNe F.v) :=
    ⟨hSubalgebraIdentity_5.1, hSubalgebraIdentity_5.2.1, E.g, E.logBound, E.hMulLeB, hSubalgebraIdentity_5.2.2.2.1⟩
  have isOpenInProof_33 : IsPolarToInvariants F.EffectiveFormInjectiveCondition := E.ℛ.topInProof_2 F.X.submoduleExpIdentity_2 initInProof_2 hSubalgebraIdentity_5.2.2.2.2 hValuationIdentityIdentity_52
  have hSubmoduleMatrixEqFix_11 : IsFixedByStabilizer F.X.submoduleExpIdentity_2 F.EffectiveFormInjectiveCondition := E.ℛ.fix F.X.submoduleExpIdentity_2 initInProof_2 hSubalgebraIdentity_5.2.2.2.2 hValuationIdentityIdentity_52
  have hKLePow : L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W F.X.V) u' F.EffectiveFormInjectiveCondition := hPrimrecSuccEqZero_3 _ isOpenInProof_33 hSubmoduleMatrixEqFix_11
  have hGenEqValuationLeOneIff : L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W F.X.V) u' (entropyFiltration E.w.W F.X.V) := hO.constSmul
  have uInProof_2 : L2Filtration.PairingsCancelOnSteps u' (entropyFiltration E.w.W F.X.V) (F.EffectiveFormInjectiveCondition ⊞₂ entropyFiltration E.w.W F.X.V) := (hO.stepInProof hKLePow hGenEqValuationLeOneIff).symm
  have spanUniv_33 : (F.EffectiveFormInjectiveCondition ⊞₂ entropyFiltration E.w.W F.X.V).firstMoment = 0 := by
    rw [L2Filtration.addIdentity, isOpenInProof_33.eNNRealLeBall, (matrixCondition hLocIdentity_9).eNNRealLeBall, add_zero]
  have hvol : E.S.integralIdentity (E.S.isUnitIffEval F.univErase_2) = 0 := (E.S.surjectiveIffValuation.integralIdentityIdentity F.univErase_2 F.univErase_2).2.1
  have hs := LamDenseIsDenseLamData.addBound_373 E.S hu' hFV hO.symm uInProof_2 spanUniv_33 _ hvol
  rw [hO.xIdentity_4 hKLePow] at hs
  have hZImpl : 0 < E.Z := by linarith [E.hZBound]
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    have := E.g.hValuePos
    positivity
  linarith

end ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory.HuLocTheory

end
