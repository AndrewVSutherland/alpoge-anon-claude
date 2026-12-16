module

public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisReductionEstimates.LiftingModels.ResIdentity
public import P.GaloisReductionEstimates.LiftingModels.PosEqTop

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResIsGaloisTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem resIdentity_28 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ}
    {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → MixedSampleSpace → expIdentity w.D ω} (hG : ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W) {TrdegSubmoduleCondition : FamElimInrDepNilData} (hBX : TrdegSubmoduleCondition.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α o => submoduleInProof_48 p (X (pos α)) o + submoduleInProof_48 p (W α) o) t ⊞₂ TrdegSubmoduleCondition.top (w.A.res p.1.P) =
      normLeBoundedContinuousFunction (w.A.res p.1.P) (fun α => submoduleInProof_48 p (W α)) t ⊞₂ TrdegSubmoduleCondition.top (w.A.res p.1.P) := by
  rw [← OfSurjectiveKerLiftMkTheory.resIdentity_26 hG hBX t _ (Or.inl rfl),
    ← OfSurjectiveKerLiftMkTheory.resIdentity_26 hG hBX t _ (Or.inr rfl), OfSurjectiveKerLiftMkTheory.posEqTop hG hBX t ht]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.ResIsGaloisTheory_2
