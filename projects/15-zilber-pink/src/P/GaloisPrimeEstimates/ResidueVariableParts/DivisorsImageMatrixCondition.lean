module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisPrimeEstimates.ResidueVariableParts.PartGram
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.Reindex
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.ErrToF
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

abbrev TopGoodCutEqnData (x y : ν) : Type := {γ : ν // γ ≠ x ∧ γ ≠ y}

def matrixInProof_57 (x y : ν) (hxy : x ≠ y) : Option (TopGoodCutEqnData x y ⊕ Unit) ≃ ν where
  toFun := fun i => i.elim x (Sum.elim Subtype.val fun _ => y)
  invFun := fun γ => if h : γ = x then none else if h' : γ = y then some (.inr ()) else some (.inl ⟨γ, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨γ, h, h'⟩ | ⟨⟩))
    · simp
    · simp [h, h']
    · simp [hxy.symm]
  right_inv := by
    intro γ
    by_cases h : γ = x
    · simp [h]
    · by_cases h' : γ = y
      · subst h'; simp [hxy.symm]
      · simp [h, h']

abbrev rowIdealSpan (AlgebraicNumbersImpl : ν → ℕ) (x y : ν) : TopGoodCutEqnData x y ⊕ Unit → ℕ := Sum.elim (fun γ => AlgebraicNumbersImpl γ.1) fun _ => AlgebraicNumbersImpl y

instance instNeZeroAlgebraicNumbers_2 (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (x y : ν) : ∀ i, NeZero (rowIdealSpan AlgebraicNumbersImpl x y i)
  | .inl γ => inferInstanceAs (NeZero (AlgebraicNumbersImpl γ.1))
  | .inr _ => inferInstanceAs (NeZero (AlgebraicNumbersImpl y))

abbrev ExpIdentityAlgebraicNumbersCarrier (w : PairMemDomUpperData L) (AlgebraicNumbersImpl : ν → ℕ) (x y : ν) : Type := ∀ γ : TopGoodCutEqnData x y, expIdentity w.D (AlgebraicNumbersImpl γ.1)

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

def DivisorsImageMatrixCondition {c : ℕ} (x y : ν) (hxy : x ≠ y) (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (τ : L ≃ₐ[ℚ] L) (matrixInProof_19 : ℝ)
    (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c (TopGoodCutEqnData x y) Unit (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y) (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y)) :
    Prop :=
  divisorsImage.τ = τ ∧ divisorsImage.matrixInProof_19 = matrixInProof_19 ∧ divisorsImage.X = X x ∧ (divisorsImage.T₀ = fun o (γ : TopGoodCutEqnData x y) => X γ.1 o) ∧ divisorsImage.T₁ = X y ∧
    divisorsImage.U (.inr ()) = X y ∧ (∀ γ, divisorsImage.U (.inl γ) = X γ.1) ∧ ∀ i, divisorsImage.a i = a (matrixInProof_57 x y hxy i.1, i.2)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory
