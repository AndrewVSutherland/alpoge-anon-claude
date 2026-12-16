import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.PrimcodableAlgebraicNumbersCondition
import P.EffectiveAbelianVarieties.BoxEnumeration.DecidableOfIffPiFinset

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open GaloisIsCommMonObjOfIsProperOfTheory GetDMulHeightTheory

structure SpecCommRingCatCondition {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (DepSubalgebraEndDegreeDepData f)) (φ : DepSubalgebraEndDegreeDepData f →+* AlgebraicNumbers) : Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut AlgebraicNumbers, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (symIdentity_5 r x)
  extend : ∀ r ∈ Z, symIdentity_5 r (pNeNatDegree f) = r ∧ ∃ γ : RingAut AlgebraicNumbers, ∀ x, γ (φ x) = φ (symIdentity_5 r x)

def PolynomialNatDegreeCondition_2 (H : ℕ) (z : AlgebraicNumbers) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧ Polynomial.aeval z P = 0

end ExplicitAbelianVarieties.AbelianVarietyEnumeration
