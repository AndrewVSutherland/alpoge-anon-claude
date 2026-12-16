import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldRingHomCondition

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory CategoryTheory

variable {K : snocLast} {A B : OverSpecGrpGaloisData K}

def InjectiveCondition_6 (φ : MatrixMvPolynomialMatrixZeroLocus B →+ MatrixMvPolynomialMatrixZeroLocus A) : Prop :=
  Function.Injective φ ∧ ∃ f : B.X ⟶ A.X, ∀ Q, (φ Q).hom = Q.hom ≫ f

def InjectiveConditionDimCondition_2 (P : Pt A (RingHom.id K)) : Prop := ∀ (B : OverSpecGrpGaloisData K) (φ : MatrixMvPolynomialMatrixZeroLocus B →+ MatrixMvPolynomialMatrixZeroLocus A) (n : ℕ),
  InjectiveCondition_6 φ → dim B < dim A → n ≠ 0 → Pt.map A (algebraMap K AlgebraicNumbers) rfl (n • P) ∉ φ.range

def InjectiveConditionDimCondition (A : OverSpecGrpGaloisData K) : Prop := ∀ (B : OverSpecGrpGaloisData K) (φ : MatrixMvPolynomialMatrixZeroLocus B →+ MatrixMvPolynomialMatrixZeroLocus A), InjectiveCondition_6 φ → dim B < dim A → dim B = 0

def NumberFieldRingHomCondition_4 : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (P : Pt A (RingHom.id K)),
  (InjectiveConditionDimCondition_2 P → OpensXIdentityCondition P) ∧ (InjectiveConditionDimCondition A → ¬ IsOfFinAddOrder P → InjectiveConditionDimCondition_2 P)

def FactorialConditionNumberField : Prop := (∀ g ≠ 0, ∃ N, FactorialCondition_6 g N) ∧ ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K)
  (e : AlgebraicNumbers →+* ℂ), ∃ k, ∀ N ≠ 0, 16 ∣ N → ∃ m, Nonempty (ChartOpensParameterLinearData A (e.comp (algebraMap K AlgebraicNumbers)) (dim A) k N m)

end ExplicitAbelianVarieties
