import P.EffectiveAbelianVarieties.RiemannForms.ComputableAddSubgroupCondition

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField CategoryTheory

def IsomorphicImpl {K : snocLast} (A B : OverSpecGrpGaloisData K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B), ∀ P, (φ P).hom = P.hom ≫ f.hom

def MatrixCondition_8 (g d n N : ℕ) : Prop := ∀ (K : snocLast) [NumberField K] (A : Fin (N + 1) → OverSpecGrpGaloisData K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, dim (A i) = g) →
  (∀ i (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), n < E.p → MvPolynomialSubtypeCondition (A i) w) → ∃ a b, a ≠ b ∧ IsomorphicImpl (A a) (A b)

def ComputableMatrixConditionCondition_2 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ n, MatrixCondition_8 g n n (B n)

def ComputableMatrixConditionCondition_3 : Prop := ∀ g d, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, MatrixCondition_8 g d n (B n)

end ExplicitAbelianVarieties
