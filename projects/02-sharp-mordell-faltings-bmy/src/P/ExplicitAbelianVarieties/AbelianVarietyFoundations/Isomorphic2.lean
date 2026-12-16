import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.SpecPrimeSpectrum
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.PrimrecGtPow

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties

open NumberField CategoryTheory

def IsomorphicImpl {K : intermediateFieldInProof_5} (A B : OverSpecGrpData K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : AlgebraMapCarrier_2 A →+ AlgebraMapCarrier_2 B), ∀ P,
    (φ P).overSpec_3 = P.overSpec_3 ≫ f.hom

def MatrixCondition_8 (g d n N : ℕ) : Prop :=
  ∀ (K : intermediateFieldInProof_5) [NumberField K] (A : Fin (N + 1) → OverSpecGrpData K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, topologicalKrullDimUnbotD (A i) = g) →
  (∀ i (w : heightOneSpectrum_2 K) (E : CharZeroIsAlgClosedCondition_7 w), n < E.p → RangePointsCondition (A i) w) → ∃ a b, a ≠ b ∧
    IsomorphicImpl (A a) (A b)

end ExplicitAbelianVarieties
