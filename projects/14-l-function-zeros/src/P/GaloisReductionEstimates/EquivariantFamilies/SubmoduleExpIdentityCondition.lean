module

public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L)

def SubmoduleExpIdentityCondition_2 {σ : Type} [Fintype σ] [DecidableEq σ] {sc : UltrafilterTendstoAtTopRepData} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, MixedSampleSpace → expIdentity w.D (q α), IsUniformLocal (fun o α => X α o) →
    w.IsHomogeneousSubalgebraCondition (w.spanUniv_8 J X) R D (ε * Real.sqrt (Fintype.card σ))

end ArtinLSeries
