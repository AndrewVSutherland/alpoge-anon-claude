module
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound
import P.GaloisReductionEstimates.LiftingModels.Height
import P.GaloisGeometryBaseChange.ResidueStepBounds.StepCondition
import P.RationalPointApproximation.StepIntegrals.IntegralIdentityEqBoundedDegree
import P.GaloisReductionEstimates.LiftingModels.HuMove
import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
import P.GaloisReductionEstimates.RationalPointHeights.FoldrLeSuppLog
import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.ToExtExtTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem logBound_186 (p : valuationSubringInProof L) {Γ₁ : Type} {W₁ : MixedSampleSpace → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, MixedSampleSpace → Θ α} (hV : IsUniformLocal fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : IsPolarToInvariants Λ) (submoduleMatrix_219 : ResidueGeometry.IsFixedByStabilizer W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, MixedSampleSpace → Γ α} (hE : ∀ α, IsDeterminedBy (E α) W₁) (hEi : MutuallyIndependent E) (s : κ → ℝ≥0) :
    (w.surjectiveIffValuation p).b (Λ ⊞₂ entropyFiltration w.W fun o α => V α o)
        ((w.surjectiveIffValuation p).isUnitIffEval (ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W (fun α => pairVariables (E α) (V α)) s)) ≤
      (w.surjectiveIffValuation p).b Λ ((w.surjectiveIffValuation p).isUnitIffEval (ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W (fun α => pairVariables (E α) (V α)) s)) +
        ∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α)) := by
  classical
  haveI : w.W.IsDense := Ext.isDense w.toSubmoduleMaskElimMaskData.toExt
  set z := ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.W (fun α => pairVariables (E α) (V α)) s with hz
  obtain ⟨B, hbasisInProof, hByIdentity_3⟩ := IsUniformLocal.rangeIdentity hV hVW
  have htop : B.top w.W = entropyFiltration w.W (fun o α => V α o) := FamElimInrDepNilData.Is.top (W := w.W) hbasisInProof
  have ihInProof_2 : L2Filtration.IsOpposite (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) := FrobeniusPrimeWitnesses.topInProof_6 w.toSubmoduleMaskElimMaskData B
  have hsum' : B.existsCharZeroIsAlgClosed w.W ⊞₂ B.top w.W = 0 := by rw [boxMidIdentityEq]; exact ihInProof_2
  have hTopEqDetLog : QuantitativeCondition w.toSubmoduleMaskElimMaskData (B.top w.W) := htop ▸ setoidKer_2 hbasisInProof.detLog
  have hMulEqMono : QuantitativeCondition w.toSubmoduleMaskElimMaskData (B.existsCharZeroIsAlgClosed w.W) := renamingConditionSubmodule B
  have hTopEqPosOfNeZero : (B.top w.W).firstMoment = 0 := hTopEqDetLog.valueEqZero_6
  have hTopInProof : (B.existsCharZeroIsAlgClosed w.W).firstMoment = 0 := hMulEqMono.valueEqZero_6
  have hSubmoduleMatrixIdentity_9 := FrobeniusPrimeWitnesses.topEqMatrix w.toSubmoduleMaskElimMaskData B hΛ (IsFixedByStabilizer.existsMvPolynomialAeval (W := w.W) submoduleMatrix_219 hByIdentity_3)
  have hx0 : (Λ ⊞₂ B.top w.W).firstMoment = 0 := by rw [L2Filtration.addIdentity, hΛ.eNNRealLeBall, hTopEqPosOfNeZero, add_zero]
  have hxk : L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (Λ ⊞₂ B.top w.W) :=
    FrobeniusPrimeWitnesses.topInProof_10 w.toSubmoduleMaskElimMaskData B hSubmoduleMatrixIdentity_9.1 (L2Filtration.IsOpposite.constSmul ihInProof_2)
  have hip : conePairing (Λ ⊞₂ B.top w.W) (B.existsCharZeroIsAlgClosed w.W) + conePairing (Λ ⊞₂ B.top w.W) (B.top w.W) = 0 := by
    have := (L2Filtration.IsOpposite.sEqStep ihInProof_2 _).1 hxk; linarith
  have hkbImpl := addBound_48 (w.surjectiveIffValuation p) (x := Λ ⊞₂ B.top w.W) hx0 hTopInProof hTopEqPosOfNeZero hsum'
    (hMulEqMono.distIdentity_36 (hxDistIdentity _) p hTopEqDetLog) hip (LeTopExfalsoTheory.integralIdentityEqZero_2 (w.surjectiveIffValuation p) z)
  rw [L2Filtration.IsOpposite.xIdentity_4 ihInProof_2 hSubmoduleMatrixIdentity_9.1] at hkbImpl
  have hZModGt : ∀ α, Loc (E α) := fun α => hW₁.rootSharpMordellConjecture (hE α)
  have hfunImpl : ∀ α, IsDeterminedBy (V α) (fun o α => V α o) := fun α o o' h => congrFun h α
  have hLocEqInr : ∀ α, Loc (V α) := fun α => hV.1.rootSharpMordellConjecture (hfunImpl α)
  have hz0Impl : z.firstMoment = 0 := by
    rw [hz, ZeroFreeHalfPlane.normLeBoundedContinuousFunction, spanEqZero_2]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [L2Filtration.mulIdentity_2, (setoidKer_2 (h := w.toSubmoduleMaskElimMaskData) ((hZModGt α).evalEqZero (hLocEqInr α))).valueEqZero_6, mul_zero]
  have hb := TendstoOrderLeOfForallPosLeAddTheory.matrixBound_25 w.toSubmoduleMaskElimMaskData p (B.existsCharZeroIsAlgClosed w.W) z
  rw [xIdentity_3 hTopInProof, xIdentity_3 hz0Impl] at hb
  have pairInProof_27 : ∀ α, -Real.log (Fintype.card (Θ α)) ≤ conePairing (B.existsCharZeroIsAlgClosed w.W) (entropyFiltration w.W (pairVariables (E α) (V α))) := by
    intro α
    have hind : Indep (E α) (V α) := hVW.symm.mono (hE α) (hfunImpl α)
    rw [(entropyFiltration_pair_and_orthogonal_of_indep (W := w.W) hind).1]
    have h1 := matrixBound (B.existsCharZeroIsAlgClosed w.W) (entropyFiltration w.W (E α)) (entropyFiltration w.W (V α))
    have hPowIdentity_19 : conePairing (B.existsCharZeroIsAlgClosed w.W) (entropyFiltration w.W (E α)) = 0 :=
      (FrobeniusPrimeWitnesses.topEqMatrix w.toSubmoduleMaskElimMaskData B (setoidKer_2 (hZModGt α)).topInProof_2
        (IsFixedByStabilizer.existsMvPolynomialAeval (W := w.W) ((submoduleMatrix_3 (W := w.W) (hZModGt α)).mono (hE α)) hByIdentity_3)).2.2
    have hVLeK := FrobeniusPrimeWitnesses.topInProof_7 w.toSubmoduleMaskElimMaskData B (LevelLift.subringInProof_29 (W := w.W) hbasisInProof ((submoduleMatrix_3 (W := w.W) (hLocEqInr α)).mono (hfunImpl α)))
    have hVs := (L2Filtration.IsOpposite.sEqStep ihInProof_2 _).1 hVLeK
    have hTendstoIdentity : conePairing (entropyFiltration w.W (V α)) (B.top w.W) = H (V α) := by
      rw [matrixIdentity, htop]; exact conePairing_eq_entropy_of_isDeterminedBy hV.1 (hfunImpl α)
    have hH := ZeroFreeHalfPlane.logBound_3 (hLocEqInr α)
    rw [matrixIdentity (B.existsCharZeroIsAlgClosed w.W) (entropyFiltration w.W (V α))] at h1
    linarith
  have hlowImpl : -(∑ α, (s α : ℝ) * Real.log (Fintype.card (Θ α))) ≤ conePairing (B.existsCharZeroIsAlgClosed w.W) z := by
    refine le_trans ?_ (ResidueGeometry.matrixBound_2 (B.existsCharZeroIsAlgClosed w.W) Finset.univ _)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [matrixIdentity_2]
    have := mul_le_mul_of_nonneg_left (pairInProof_27 α) (NNReal.coe_nonneg (s α))
    linarith
  rw [← htop]
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.ToExtExtTheory
