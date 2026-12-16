module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem locEqPos {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → MixedSampleSpace → expIdentity w.D ω} (hG : ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W) :
    ∃ (k : mixedRenamingGroup) (TrdegSubmoduleCondition BallEvalCondition : FamElimInrDepNilData), (∀ γ, moveVar k (X γ) = submoduleExpIdentity w X pos W γ) ∧ (∀ α, moveVar k (W α) = W α) ∧
      TrdegSubmoduleCondition.Is (fun o α => X (pos α) o) ∧ BallEvalCondition.Is (fun o α => W α o) ∧ BallEvalCondition.LocSetoidCondition (fun o γ => X γ o) ∧
      TrdegSubmoduleCondition.LocSetoidCondition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) := by
  classical
  obtain ⟨eqvInProof_51, hValuationEqValuationIff, indepInProof_38⟩ := indepIff.mp hG.hGt
  let e : (κ → expIdentity w.D ω) → (∀ γ, expIdentity w.D (AlgebraicNumbersImpl γ)) ≃ (∀ γ, expIdentity w.D (AlgebraicNumbersImpl γ)) := fun z =>
    Equiv.piCongrRight fun γ =>
      if h : ∃ α, pos α = γ then Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule 1) (AlgebraicNumbersImpl γ) (lieLeNorm (w.linearIndependentMemSubmodule 1) (z h.choose)))
      else Equiv.refl _
  obtain ⟨k, hk1Impl, hk2Impl⟩ := locIdentity_5 hG.hGt_2 indepInProof_38 e
  have realInProof_48 : ∀ γ, moveVar k (X γ) = submoduleExpIdentity w X pos W γ := by
    intro γ
    funext o
    have h1 : moveVar k (X γ) o = e (fun α => W α o) (fun γ => X γ o) γ := congrFun (congrFun hk1Impl o) γ
    rw [h1]
    by_cases h : ∃ α, pos α = γ
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_pos h]
      unfold submoduleExpIdentity
      rw [dif_pos h]
      rfl
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_neg h]
      unfold submoduleExpIdentity
      rw [dif_neg h]
      rfl
  have hAddIdentity_12 : ∀ α, moveVar k (W α) = W α := fun α => funext fun o => congrFun (congrFun hk2Impl o) α
  let sp : ((∀ γ, expIdentity w.D (AlgebraicNumbersImpl γ)) × (κ → expIdentity w.D ω)) ≃
      ((∀ α, expIdentity w.D (AlgebraicNumbersImpl (pos α))) × ((∀ γ : {γ // γ ∉ Set.range pos}, expIdentity w.D (AlgebraicNumbersImpl γ.1)) ×
        (κ → expIdentity w.D ω))) :=
    ((Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range pos) (fun γ => expIdentity w.D (AlgebraicNumbersImpl γ))).prodCongr
      (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.piCongrLeft' (fun γ : Set.range pos => expIdentity w.D (AlgebraicNumbersImpl γ.1))
          (Equiv.ofInjective pos hG.inj).symm).prodCongr (Equiv.refl _)))
  have hu : IsUniformLocal (pairVariables (fun o α => X (pos α) o)
      (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) :=
    ExportDependsOnTheory.submoduleIndep hG.hGt sp
  obtain ⟨hUNotMemP, -, qParamInProof_5⟩ := indepIff.mp hu
  obtain ⟨TrdegSubmoduleCondition, hBX, hRangeGt⟩ := IsUniformLocal.rangeIdentity hUNotMemP qParamInProof_5
  obtain ⟨BallEvalCondition, hBMemW, hRangeIdentity_60⟩ := IsUniformLocal.rangeIdentity hValuationEqValuationIff indepInProof_38.symm
  exact ⟨k, TrdegSubmoduleCondition, BallEvalCondition, realInProof_48, hAddIdentity_12, hBX, hBMemW, hRangeIdentity_60, hRangeGt⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition
