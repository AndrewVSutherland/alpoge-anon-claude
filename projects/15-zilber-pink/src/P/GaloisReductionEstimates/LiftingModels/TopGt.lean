module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem spanInProof_13 {K : Type} [Field K] {W : GaussianGeometry K} {Ξ hyInProof_2 : W.M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2)
    {ι : Type} (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (u i)) :
    L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (boxSum s u) := by
  apply L2Filtration.IsOpposite.comapBoundHA powerSeriesCoeff_13
  have h₁ := matrixBound_2 Ξ s u
  have h₂ := matrixBound_2 hyInProof_2 s u
  have h₀ : ∑ i ∈ s, (conePairing Ξ (u i) + conePairing hyInProof_2 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [matrixIdentity Ξ, matrixIdentity hyInProof_2]; exact L2Filtration.IsOpposite.evalIffAeval powerSeriesCoeff_13 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [matrixIdentity (boxSum s u) Ξ, matrixIdentity (boxSum s u) hyInProof_2]
  linarith

theorem quantitativeInProof_23 {B : FamElimInrDepNilData} {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : B.LocSetoidCondition Z)
    (hf : IsDeterminedBy Z' Z) : B.LocSetoidCondition Z' := by
  obtain ⟨⟨I, hI⟩, hc⟩ := h
  exact ⟨⟨I, fun x y hxy => hf x y (hI hxy)⟩, fun x y hxy => hf x y (hc hxy)⟩

theorem topRes {w : PairMemDomUpperData L} (p : valuationSubringInProof L) {B : FamElimInrDepNilData} {Γ Δ : Type} {Y : MixedSampleSpace → Δ} (matrixInProof_88 : B.Is Y)
    {Z : MixedSampleSpace → Γ} (hZImpl : B.LocSetoidCondition Z) :
    L2Filtration.PairingsCancelOnSteps (B.top (w.A.res p.1.P)) (B.existsCharZeroIsAlgClosed (w.A.res p.1.P)) (entropyFiltration (w.A.res p.1.P) Z) := by
  haveI : w.W.IsDense := w.toSubmoduleMaskElimMaskData.isDense
  have ihInProof_2 : L2Filtration.IsOpposite (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) := topInProof_6 w.toSubmoduleMaskElimMaskData B
  have hy : L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (entropyFiltration w.W Z) :=
    (topEqMatrix w.toSubmoduleMaskElimMaskData B (matrixCondition hZImpl.1) (IsFixedByStabilizer.existsMvPolynomialAeval (submoduleMatrix_3 hZImpl.1) hZImpl)).1
  have htop : B.top w.W = entropyFiltration w.W Y := by
    have hB' : Setoid.ker Y = B.existsArithmeticAbelianHeights := matrixInProof_88
    unfold entropyFiltration FamElimInrDepNilData.top
    rw [hB']
  have hu : QuantitativeCondition w.toSubmoduleMaskElimMaskData (B.top w.W) := by
    rw [htop]
    exact setoidKer_2 matrixInProof_88.detLog
  have hu' : QuantitativeCondition w.toSubmoduleMaskElimMaskData (B.existsCharZeroIsAlgClosed w.W) := renamingConditionSubmodule B
  have hr : L2Filtration.IsOpposite (w.resInProof p (B.top w.W)) (w.resInProof p (B.existsCharZeroIsAlgClosed w.W)) := by
    simpa only [one_smul] using resTop w.toSubmoduleMaskElimMaskData p B 1
  have hk := (resEqMatrix w.toSubmoduleMaskElimMaskData p hu hu' ihInProof_2 ihInProof_2 hy hr).1
  rwa [resEqTop w.toSubmoduleMaskElimMaskData p B, resIdentity_13 w.toSubmoduleMaskElimMaskData p B, resIdentity_4 w.toSubmoduleMaskElimMaskData p hZImpl.1] at hk

theorem topGt {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → MixedSampleSpace → expIdentity w.D ω} (hG : ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W) {k : mixedRenamingGroup} {TrdegSubmoduleCondition BallEvalCondition : FamElimInrDepNilData}
    (hk : ∀ γ, moveVar k (X γ) = submoduleExpIdentity w X pos W γ) (hAddIdentity_12 : ∀ α, moveVar k (W α) = W α)
    (hBX : TrdegSubmoduleCondition.Is (fun o α => X (pos α) o)) (hBMemW : BallEvalCondition.Is (fun o α => W α o))
    (hGt_11 : BallEvalCondition.LocSetoidCondition (fun o γ => X γ o))
    (hRangeGt : TrdegSubmoduleCondition.LocSetoidCondition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    L2Filtration.PairingsCancelOnSteps (TrdegSubmoduleCondition.top (w.A.res p.1.P)) (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed (w.A.res p.1.P)) (normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (W α)) t) ∧
      L2Filtration.PairingsCancelOnSteps (TrdegSubmoduleCondition.top (w.A.res p.1.P)) (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed (w.A.res p.1.P)) (BallEvalCondition.top (w.A.res p.1.P)) := by
  have hWt : TrdegSubmoduleCondition.LocSetoidCondition (fun o α => W α o) :=
    quantitativeInProof_23 hRangeGt fun o o' h => congrArg Prod.snd h
  have ihInProof_2 : L2Filtration.IsOpposite (TrdegSubmoduleCondition.top (w.A.res p.1.P)) (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed (w.A.res p.1.P)) := FamElimInrDepNilData.topInProof TrdegSubmoduleCondition
  refine ⟨?_, ?_⟩
  · unfold normLeBoundedContinuousFunction
    refine spanInProof_13 ihInProof_2 _ fun α _ => ihInProof_2.smulStep ?_ _
    refine topRes p hBX (quantitativeInProof_23 hWt fun o o' h => ?_)
    show p.1.ι (w.submoduleInProof_5 1 (W α) o) = p.1.ι (w.submoduleInProof_5 1 (W α) o')
    have h2 : W α o = W α o' := congrFun h α
    simp only [PairMemDomUpperData.submoduleInProof_5, h2]
  · have htop : BallEvalCondition.top (w.A.res p.1.P) = entropyFiltration (w.A.res p.1.P) (fun o α => W α o) := by
      have hB' : Setoid.ker (fun o α => W α o) = BallEvalCondition.existsArithmeticAbelianHeights := hBMemW
      unfold entropyFiltration FamElimInrDepNilData.top
      rw [hB']
    rw [htop]
    exact topRes p hBX hWt

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResIsGaloisTheory
