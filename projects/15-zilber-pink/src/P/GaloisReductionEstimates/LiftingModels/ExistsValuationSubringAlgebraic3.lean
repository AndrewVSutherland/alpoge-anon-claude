module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeMul
public import P.GaloisReductionEstimates.LiftingModels.RangeLeCard
public import P.GaloisPrimeEstimates.ModulusChanges.ExpIdentityMembership
public import P.GaloisReductionEstimates.LiftingModels.PosTEq
public import P.GaloisReductionEstimates.LiftingModels.PartPos
public import P.GaloisReductionEstimates.LiftingModels.ResIdentity3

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

theorem existsValuationSubringAlgebraic_13 (hH : NeZeroMeasurableConditionCondition L) :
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
      dist (k • (w.resInProof p (Λ.mvPolynomialEqAeval X) ⊞₂ BallEvalCondition.top (w.A.res p.1.P))) (w.resInProof p (Λ.mvPolynomialEqAeval X) ⊞₂ BallEvalCondition.top (w.A.res p.1.P)) ≤ 50 * sc.e := by
  obtain ⟨c1, h1⟩ := TEqSideTheory.expIdentityMembership (L := L)
  obtain ⟨c2, h2⟩ := TEqSideTheory.liftInProof_4 (L := L)
  obtain ⟨c3Impl, h3⟩ := TEqSideTheory.mvPolynomialPolynomial_4 (L := L)
  refine ⟨c1 + c2 + c3Impl, ?_⟩
  intro c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X pos ω _ W hG k TrdegSubmoduleCondition BallEvalCondition realInProof_48 hAddIdentity_12 hBX hBMemW _ _
  have hE := h1 c (by omega) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X pos ω W hG
  obtain ⟨hinImpl, hcTImpl, hlo, locInProof_66, hZu, hcard⟩ := h2 c (by omega) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X pos ω W hG
  obtain ⟨hXs, hXLeExp, hpr, hfix⟩ := h3 c (by omega) cF hcF w sc g realInProof σ p κ K ν AlgebraicNumbersImpl a bindInProof Λ X pos ω W hG
  have hRingHomIdentity_3 : moveVar k (fun o α => W α o) = fun o α => W α o := by
    funext o α
    exact congrFun (hAddIdentity_12 α) o
  have hindep : Indep (fun o γ => X γ o) (fun o α => W α o) :=
    IsUniformLocal.pEqZero (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.hGt
  have hc0 : (Λ.mvPolynomialEqAeval X).firstMoment = 0 := (Λ.submoduleGt_14 hXLeExp).1
  have hred := TEqSideTheory.resIdentity_17 w p hfix hc0 hindep locInProof_66
  have hF : BallEvalCondition.top (w.A.res p.1.P) = entropyFiltration (w.A.res p.1.P) (fun o α => W α o) := hBMemW.top
  rw [hF, ← hred]
  have hk : ∀ y : w.W.M.F, k • w.resInProof p y = w.resInProof p (k • y) := fun y => by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix]
    exact (SubmoduleMaskElimMaskData.resIdentity_5 (h := w.toSubmoduleMaskElimMaskData) p k y).symm
  rw [hk]
  refine (SubmoduleMaskElimMaskData.distBound_3 (h := w.toSubmoduleMaskElimMaskData) p _ _).trans ?_
  rw [isometrySmulLipschitzWithEq, locIdentity k locInProof_66, hRingHomIdentity_3, NcardUnivNcardImageLeTheory.existsSmulInvSmulCastNeZero Λ X (submoduleExpIdentity w X pos W) hXLeExp k realInProof_48]
  refine w.distLeMul_24 hinImpl hcTImpl (fun i => (hG.hCtxIdentity.1 i).1) (fun i m μ => (hG.hCtxIdentity.1 i).2.2 m μ)
    (Λ.submoduleGt_14 hXLeExp) (Λ.submoduleGt_14 hXs) locInProof_66 hZu hcard (fun γ z => TEqSideTheory.posInProof_2 w pos γ z)
    (m := 1) one_pos (by exact_mod_cast hlo) (fun γ => hpr γ) hE

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResNeZeroTheory
