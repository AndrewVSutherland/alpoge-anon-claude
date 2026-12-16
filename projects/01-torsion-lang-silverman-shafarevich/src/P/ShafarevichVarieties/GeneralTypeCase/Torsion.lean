import P.ShafarevichVarieties.GeneralTypeCase.IsFunctionField

noncomputable section

open MvPolynomial ProjectiveVarieties.SmoothCase ProjectiveVarieties.BirationalCase

namespace ProjectiveVarieties.SummandCompactnessTheory

def CharZeroIntermediateFieldCondition_2 (a b : ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, IdealMvPolynomialCutMoveData n d a b I →
    MvPolynomialIsHomogeneousCondition_13 I → (∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → IsSmoothMoveCondition n O I) →
      ∃ g : GL (Fin N) K, move g I ∈ s

def TorsionImpl : Prop := ∀ a, 0 < a → CharZeroIntermediateFieldCondition_2 a 0

def ProjectiveVarietiesCondition_9 : Prop := ∀ a b, 0 < a → 0 < b → CharZeroIntermediateFieldCondition_2 a b

def IsSmoothIsSaturatedCondition {N : ℕ} {K : Type} [Field K] (n d : ℕ) (T : Finset K) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  IsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), IsFunctionField I x → GT.GeneralType K R) ∧
      ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → IsSmoothMoveCondition n O I

def CharZeroIntermediateFieldCondition : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, IsSmoothIsSaturatedCondition n d T I → ∃ J ∈ s, Birational K I J

end ProjectiveVarieties.SummandCompactnessTheory
