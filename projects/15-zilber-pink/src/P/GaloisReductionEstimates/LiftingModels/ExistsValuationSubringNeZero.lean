module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentityEqW
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.GaloisReductionEstimates.LiftingModels.ResTop
import P.GaloisReductionEstimates.LiftingModels.HuMove
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
import P.GaloisReductionEstimates.EquivariantFamilies.ZilberPinkHeightsIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixConditionSpan (w : PairMemDomUpperData L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, IsPolarToInvariants (u i)) : IsPolarToInvariants (boxSum s u) := by
  unfold boxSum
  have key : ∀ l : List σ, (∀ i ∈ l, IsPolarToInvariants (u i)) → IsPolarToInvariants ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.isDense
      exact ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.matrixCondition_3
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.isClosedMatrixCondition w.toSubmoduleMaskElimMaskData.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem submoduleMatrixGtSpan (w : PairMemDomUpperData L) {Δ : Type} {Z : MixedSampleSpace → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, ResidueGeometry.IsFixedByStabilizer Z (u i)) : ResidueGeometry.IsFixedByStabilizer Z (boxSum s u) := by
  unfold boxSum
  have key : ∀ l : List σ, (∀ i ∈ l, ResidueGeometry.IsFixedByStabilizer Z (u i)) →
      ResidueGeometry.IsFixedByStabilizer Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact valueEqZero_4 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact ENNRealIsDenseTheory.submoduleMatrixGt (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem existsValuationSubringNeZero_2 (hH : NeZeroMeasurableConditionCondition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.IntegralIdentityLogCondition N), (∀ α, K.NumberFieldCloseLogHeightSetupData (N α)) →
    ∀ (Ls : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) {Δ : Type} [Fintype Δ] (X : MixedSampleSpace → Δ), IsUniformLocal X →
      IsUniformLocal (fun o => fun α : {α // α ≠ α₀} => Ls α o) →
      Indep (fun o => fun α : {α // α ≠ α₀} => Ls α o) X →
    ∀ L₀ : MixedSampleSpace → expIdentity w.D (N α₀), IsUniformLocal L₀ → Indep L₀ (fun o => (X o, fun α : {α // α ≠ α₀} => Ls α o)) →
      conePairing (w.resInProof p (K.U.rationalPointEqOne N hN (Function.update Ls α₀ L₀))) (entropyFiltration (w.A.res p.1.P) X) ≤ 0 := by
  refine ⟨0, fun c _ cF w sc g realInProof σ p κ _ _ K α₀ N _ hN _ Ls Δ _ X evalInProof_31 hConstantZeroIdentity hPrimrecSuccEqZero_7 L₀ realInProof_184 realInProof_183 => ?_⟩
  classical
  haveI : w.W.IsDense := Ext.isDense w.toSubmoduleMaskElimMaskData.toExt
  set hValuePos_12 : MixedSampleSpace → ∀ α : {α // α ≠ α₀}, expIdentity w.D (N α) := fun o α => Ls α o with submoduleExpIdentity_36
  set submoduleExpIdentity_33 := Function.update Ls α₀ L₀ with updateInProof_24
  set T : MixedSampleSpace → ∀ α, expIdentity w.D (N α) := fun o α => submoduleExpIdentity_33 α o with hT
  have h1 : Indep L₀ (pairVariables X hValuePos_12) := realInProof_183
  have h2 : Indep X (pairVariables L₀ hValuePos_12) := (Indep.elimInProof h1 hPrimrecSuccEqZero_7.symm).2
  have hAlgebraMapEqAeval_2 : IsDeterminedBy T (pairVariables L₀ hValuePos_12) := by
    intro o o' h
    simp only [pairVariables, Prod.mk.injEq] at h
    funext α
    rcases eq_or_ne α α₀ with rfl | hα
    · simp only [hT, updateInProof_24, Function.update_self, h.1]
    · simp only [hT, updateInProof_24, Function.update_of_ne hα]
      exact congrFun h.2 ⟨α, hα⟩
  have hNormLeT : Indep X T := h2.mono (fun _ _ h => h) hAlgebraMapEqAeval_2
  obtain ⟨B, hBX, hByIdentity_3⟩ := IsUniformLocal.rangeIdentity evalInProof_31 hNormLeT
  have hunif : ∀ α, IsUniformLocal (submoduleExpIdentity_33 α) := by
    intro α
    rcases eq_or_ne α α₀ with rfl | hα
    · simpa [updateInProof_24] using realInProof_184
    · rw [updateInProof_24, Function.update_of_ne hα]
      exact ((iffCardSubmoduleIndep (E := fun α : {α // α ≠ α₀} => Ls α.1)).mp hConstantZeroIdentity).1 ⟨α, hα⟩
  set y := K.U.rationalPointEqOne N hN submoduleExpIdentity_33 with hy
  have minpolyInProof_4 : IsPolarToInvariants y := by
    rw [hy]; unfold ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NeZeroCardLogPartData.rationalPointEqOne
    exact matrixConditionSpan w _ fun α _ => (K.U.idealUpdateMembership α (N α) _ _).topInProof_2 (submoduleExpIdentity_33 α) (hunif α)
  have nonnegativeGt : ResidueGeometry.IsFixedByStabilizer T y := by
    rw [hy]; unfold ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NeZeroCardLogPartData.rationalPointEqOne
    exact submoduleMatrixGtSpan w _ fun α _ =>
      ((K.U.idealUpdateMembership α (N α) _ _).fix (submoduleExpIdentity_33 α) (hunif α)).mono (fun o o' h => congrFun h α)
  have htop : B.top w.W = entropyFiltration w.W X := FamElimInrDepNilData.Is.top (W := w.W) hBX
  have ihInProof_2 : L2Filtration.IsOpposite (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) := topInProof_6 w.toSubmoduleMaskElimMaskData B
  have hTopEqDetLog : QuantitativeCondition w.toSubmoduleMaskElimMaskData (B.top w.W) := htop ▸ setoidKer_2 hBX.detLog
  have hMulEqMono : QuantitativeCondition w.toSubmoduleMaskElimMaskData (B.existsCharZeroIsAlgClosed w.W) := renamingConditionSubmodule B
  have hk := topEqMatrix w.toSubmoduleMaskElimMaskData B minpolyInProof_4 (IsFixedByStabilizer.existsMvPolynomialAeval (W := w.W) nonnegativeGt hByIdentity_3)
  have hr : L2Filtration.IsOpposite (w.toSubmoduleMaskElimMaskData.resInProof p (B.top w.W)) (w.toSubmoduleMaskElimMaskData.resInProof p (B.existsCharZeroIsAlgClosed w.W)) := by
    simpa only [one_smul] using resTop w.toSubmoduleMaskElimMaskData p B 1
  have hrk := resEqMatrix w.toSubmoduleMaskElimMaskData p hTopEqDetLog hMulEqMono ihInProof_2 ihInProof_2 hk.1 hr
  have hred : w.resInProof p (B.top w.W) = entropyFiltration (w.A.res p.1.P) X := by
    rw [htop]; exact resIdentity_4 w.toSubmoduleMaskElimMaskData p evalInProof_31.1
  rw [← hred]
  have := hrk.2.1
  rw [matrixIdentity y, hk.2.1] at this
  exact this.le

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.TEqIndepTheory
