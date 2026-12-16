import P.EffectiveFunctionFields.DivisorialForms.AvoidsCenters

namespace Arithmetic.HeightTransfer

open MilnorWood MilnorWood.Cone MilnorWood.TupleHeightInequality

def CharZeroIsDomainCondition : Prop := ∀ (B : Type) [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra ℚ B]
  [Algebra.EssFiniteType ℚ B] [Algebra.FormallySmooth ℚ B], IsIntegrallyClosed B

def MvPolynomialEvalCondition_23 : Prop := ∀ (K : Type) [Field K] (B : Subring K), IsNoetherianRing B → IsIntegrallyClosed B →
  IsFractionRing B K → ∀ x ∉ B, ∃ O : Subring K, B ≤ O ∧ (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) ∧
    (∀ y ∈ O, ∃ b ∈ B, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ O ∧ y = b * s⁻¹) ∧ x ∉ O

def IsDomainIsNoetherianRingCondition : Prop := ∀ (n : ℕ) (X : submoduleInProof_4 n) (A : Subalgebra ℚ X.K), A.FG → Algebra.FormallySmooth ℚ A →
  IsFractionRing A X.K → (∀ i, X.τ i ∈ A) → (∀ i, ∀ w ∈ A, X.D i w ∈ A) → ∀ φ ∉ A, ∃ O : ValuationSubring X.K,
    IsDivisorialImpl n O ∧ (∀ w ∈ A, w ∈ O) ∧ φ ∉ O ∧ ∀ u, ((∀ l, O.valuation (u l) = 1) → eNNReal_2 X.D u ∈ O) ∧
      ∀ π, O.valuation π < 1 → π * eNNReal_2 X.D u ∈ O

def SmoothEtaleChartCondition : Prop := CharZeroIsDomainCondition → MvPolynomialEvalCondition_23 → SubmoduleValuationSubringCondition_4 → IsDomainIsNoetherianRingCondition

end Arithmetic.HeightTransfer
