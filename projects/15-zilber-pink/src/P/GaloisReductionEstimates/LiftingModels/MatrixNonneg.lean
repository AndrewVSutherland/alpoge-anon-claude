module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition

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

theorem matrixNonneg_13 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → MixedSampleSpace → expIdentity w.D ω} (hG : ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W) {k : mixedRenamingGroup} {TrdegSubmoduleCondition BallEvalCondition : FamElimInrDepNilData}
    (hk : ∀ γ, moveVar k (X γ) = submoduleExpIdentity w X pos W γ) (hAddIdentity_12 : ∀ α, moveVar k (W α) = W α)
    (hBX : TrdegSubmoduleCondition.Is (fun o α => X (pos α) o)) (hBMemW : BallEvalCondition.Is (fun o α => W α o))
    (hGt_11 : BallEvalCondition.LocSetoidCondition (fun o γ => X γ o))
    (hRangeGt : TrdegSubmoduleCondition.LocSetoidCondition (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    0 ≤ conePairing (BallEvalCondition.top (w.A.res p.1.P)) (resInProof_3 w p X pos t) := by
  have indepInProof_38 : Indep (fun o γ => X γ o) (fun o α => W α o) := (indepIff.1 hG.hGt).2.2
  have htermImpl : ∀ α, conePairing (BallEvalCondition.top (w.A.res p.1.P)) (t α • entropyFiltration (w.A.res p.1.P) (submoduleInProof_48 p (X (pos α)))) = 0 := by
    intro α
    have hI : Indep (fun o α => W α o) (submoduleInProof_48 p (X (pos α))) := by
      refine indepInProof_38.symm.mono (fun _ _ h => h) ?_
      intro o o' h
      have h1 : X (pos α) o = X (pos α) o' := congrFun h (pos α)
      simp only [submoduleInProof_48, PairMemDomUpperData.submoduleInProof_5, h1]
    rw [hBMemW.top, matrixIdentity_2, (entropyFiltration_pair_and_orthogonal_of_indep hI).2, mul_zero]
  have hsum := matrixBound_2 (BallEvalCondition.top (w.A.res p.1.P)) Finset.univ
    (fun α => t α • entropyFiltration (w.A.res p.1.P) (submoduleInProof_48 p (X (pos α))))
  simp only [htermImpl, Finset.sum_const_zero] at hsum
  simpa [resInProof_3, normLeBoundedContinuousFunction] using hsum

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResIsGaloisTheory
