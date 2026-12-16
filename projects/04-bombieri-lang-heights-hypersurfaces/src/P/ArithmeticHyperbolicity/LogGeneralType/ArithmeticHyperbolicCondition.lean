import P.ArithmeticHyperbolicity.ModelsAndBlowups.Dominates
import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition

open MvPolynomial

namespace Arithmetic.Hyperbolic

def CharZeroMvPolynomialCondition_64 : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  NoEntireCurve {y : Space N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def CharZeroMvPolynomialCondition_54 : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G ∪ H, ∃ e, g.IsHomogeneous e) →
  HyperbolicModulo {y : Space N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | (∀ g ∈ G, aeval x.rep g = 0) ∧ ∃ h ∈ H, aeval x.rep h ≠ 0}.Finite

def ArithmeticHyperbolicCondition_48 : Prop :=
  BombieriLang.CharZeroIntermediateFieldCondition_41 → ProjectivizationInfiniteCondition → HasTrdegFunctionFieldCondition → CharZeroMvPolynomialCondition_64

def ArithmeticHyperbolicCondition_52 : Prop := BombieriLang.CharZeroIntermediateFieldCondition_41 → ProjectivizationInfiniteCondition → ModelMvPolynomialCondition → CharZeroMvPolynomialCondition_54

end Arithmetic.Hyperbolic
