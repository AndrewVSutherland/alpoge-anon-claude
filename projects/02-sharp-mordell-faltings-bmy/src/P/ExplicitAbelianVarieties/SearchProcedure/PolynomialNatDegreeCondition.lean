import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.SpecPrimeSpectrum
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.PrimrecGtPow
import P.ExplicitAbelianVarieties.SearchProcedure.Below

open ExplicitBounds.DimCondition
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

structure SpecCommRingCatCondition {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (DepSubalgebraEndDegreeDepData f)) (φ : DepSubalgebraEndDegreeDepData f →+* AlgebraicClosureCarrier) :
    Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut AlgebraicClosureCarrier, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (symIdentity_5 r x)
  extend : ∀ r ∈ Z, symIdentity_5 r (pNeNatDegree f) = r ∧ ∃ γ : RingAut AlgebraicClosureCarrier, ∀ x, γ (φ x) = φ (symIdentity_5 r x)

def PolynomialNatDegreeCondition_2 (H : ℕ) (z : AlgebraicClosureCarrier) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
