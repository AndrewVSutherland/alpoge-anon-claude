module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
public import P.GaloisReductionEstimates.LiftingModels.Height

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResNeZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem spanInProof_12 {K : Type} [Field K] {W : GaussianGeometry K} {Ξ hyInProof_2 : W.M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (u i)) : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (boxSum s u) := by
  apply L2Filtration.IsOpposite.comapBoundHA powerSeriesCoeff_13
  have h₁ := matrixBound_2 Ξ s u
  have h₂ := matrixBound_2 hyInProof_2 s u
  have h₀ : ∑ i ∈ s, (conePairing Ξ (u i) + conePairing hyInProof_2 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [matrixIdentity Ξ, matrixIdentity hyInProof_2]; exact L2Filtration.IsOpposite.evalIffAeval powerSeriesCoeff_13 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [matrixIdentity (boxSum s u) Ξ, matrixIdentity (boxSum s u) hyInProof_2]
  linarith

theorem existsValuationSubringAlgebraic_9 (hH : NeZeroMeasurableConditionCondition L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof)
      (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → MixedSampleSpace → expIdentity w.D ω),
      ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W →
    ∀ (k : mixedRenamingGroup) (TrdegSubmoduleCondition BallEvalCondition : FamElimInrDepNilData), (∀ γ, moveVar k (X γ) = submoduleExpIdentity w X pos W γ) → (∀ α, moveVar k (W α) = W α) →
      TrdegSubmoduleCondition.Is (fun o α => X (pos α) o) → BallEvalCondition.Is (fun o α => W α o) → BallEvalCondition.LocSetoidCondition (fun o γ => X γ o) →
      TrdegSubmoduleCondition.LocSetoidCondition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      L2Filtration.PairingsCancelOnSteps (TrdegSubmoduleCondition.top (w.A.res p.1.P)) (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed (w.A.res p.1.P)) (w.resInProof p (Λ.mvPolynomialEqAeval X)) := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X pos ω _ W hG k TrdegSubmoduleCondition BallEvalCondition _ _ hBX _ _ hRangeGt
  haveI : w.W.IsDense := w.isDense
  have hU : ∀ γ, IsUniformLocal (X γ) := (iffCardSubmoduleIndep.1 hG.hGt_2).1
  have ihInProof_2 : L2Filtration.IsOpposite (TrdegSubmoduleCondition.top w.W) (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W) := topInProof_6 w.toSubmoduleMaskElimMaskData TrdegSubmoduleCondition
  have nonnegativeLeMax : ∀ γ, L2Filtration.PairingsCancelOnSteps (TrdegSubmoduleCondition.top w.W) (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := hγ
      have hfix : ResidueGeometry.IsFixedByStabilizer (fun o α' => X (pos α') o) (Λ.part (pos α) (X (pos α))) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h α
      exact topInProof_7 w.toSubmoduleMaskElimMaskData TrdegSubmoduleCondition (LevelLift.subringInProof_29 hBX hfix)
    · have hfix : ResidueGeometry.IsFixedByStabilizer (fun o => ((fun γ' : {γ // γ ∉ Set.range pos} => X γ'.1 o), fun α => W α o))
          (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun (congrArg Prod.fst h) ⟨γ, hγ⟩
      exact (topEqMatrix w.toSubmoduleMaskElimMaskData TrdegSubmoduleCondition (Λ.topInProof_2 _ _ (hU _)) (hfix.existsMvPolynomialAeval hRangeGt)).1
  have hptImpl : L2Filtration.PairingsCancelOnSteps (TrdegSubmoduleCondition.top w.W) (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W) (Λ.mvPolynomialEqAeval X) :=
    spanInProof_12 ihInProof_2 _ fun γ _ => nonnegativeLeMax γ
  have htop : entropyFiltration w.W (fun o α => X (pos α) o) = TrdegSubmoduleCondition.top w.W := by
    simp only [entropyFiltration, FamElimInrDepNilData.top]
    rw [show Setoid.ker (fun o α => X (pos α) o) = TrdegSubmoduleCondition.existsArithmeticAbelianHeights from hBX]
  have hpu : QuantitativeCondition w.toSubmoduleMaskElimMaskData (TrdegSubmoduleCondition.top w.W) := htop ▸ setoidKer_2 (h := w.toSubmoduleMaskElimMaskData) (FamElimInrDepNilData.Is.detLog hBX)
  have hr := resTop w.toSubmoduleMaskElimMaskData p TrdegSubmoduleCondition 1
  simp only [one_smul] at hr
  have hk := (resEqMatrix w.toSubmoduleMaskElimMaskData p hpu (renamingConditionSubmodule TrdegSubmoduleCondition) ihInProof_2 ihInProof_2 hptImpl hr).1
  rwa [resEqTop, resIdentity_13] at hk

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResNeZeroTheory
