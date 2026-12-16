import P.EffectiveAbelianVarieties.RiemannForms.ComputableNumberFieldCondition
import P.EffectiveAbelianVarieties.RiemannForms.ComputableNumberFieldCondition2

namespace ExplicitAbelianVarieties

open Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField

def NumberFieldAlgebraicNumbersCondition_2 (b n : ℕ) (P : ∀ {K : snocLast} {A : OverSpecGrpGaloisData K} {e g}, AlgebraicNumbersChartOpensComplex A e g → Prop) : Prop :=
  ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ) (g : ℕ) (F : AlgebraicNumbersChartOpensComplex A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), n < E.p → MvPolynomialSubtypeCondition A w) → P F

def ValuationSubringRegularOnCondition {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop := ThetaCharacteristics.K.subringMvPolynomial Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ addSubgroupInProof_3 Ω) ∧ ∀ z ∈ addSubgroupInProof_3 Ω, k • N *ᵥ z ∈ Λ

def ComputableAddSubgroupCondition_2 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j Ω, 2 * h ≤ t → MatrixAddSubgroupCondition Λ W → BijectiveCondition (matrixInProof_84 W) j →
  SubringMatrixAddSubgroupCondition j (-J (Fin h) ℤ) t → ValuationSubringRegularOnCondition Λ Ω t.factorial → MatrixCondition_14 Ω W (H t).factorial

variable (β : ℕ → ℕ)

def ComputableMatrixCondition_2 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, NumberFieldDimCondition_5 (β n) n fun {g} Λ =>
  ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
    MatrixAddSubgroupCondition Λ Ω ∧ NumberFieldExpCondition_3 (H n) Ω ∧ BijectiveCondition (matrixInProof_84 Ω) j ∧ SubringMatrixAddSubgroupCondition j (-J _ ℤ) (H n)

def ComputableFactorialCondition_3 : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, NumberFieldDimCondition_5 (β n) n fun Λ =>
  ∀ Ω, ValuationSubringRegularOnCondition Λ Ω k.factorial → NumberFieldExpCondition_3 (H n k) Ω

def ComputableComplexCondition : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, NumberFieldAlgebraicNumbersCondition_2 (β n) n fun F =>
  MatrixTraceCondition_2 F.complex (H n).factorial ∧ ∃ E, MatrixAlternatingPosDefComplexData F.complex E (H n).factorial

def ComputableComplexCondition_2 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, NumberFieldAlgebraicNumbersCondition_2 (β n) n fun F =>
  ∀ χ, AlgebraicNumbersCondition_2 χ → ∃ E, MatrixAlternatingPosDefComplexData F.complex E (H n).factorial ∧ ∀ s, ComplexCondition (F.law s) (χ s) E E

def ComputableMatrixCondition_6 : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ ∀ n k,
  ∃ S : ∀ g, Finset (Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ × Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ), (∀ g, (S g).card ≤ B n k) ∧
    NumberFieldAlgebraicNumbersCondition_2 (β n) n fun {_ _ _ g} F => ∀ E, MatrixAlternatingPosDefComplexData F.complex E k.factorial →
      ∃ x ∈ S g, ∃ a, IsUnit a ∧ ComplexCondition_2 F.complex x.1 a ∧ aᵀ * x.2 * a = E

def ComputableMatrixConditionCondition : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∀ g ≤ β n, MatrixCondition_8 g (min (β n) n) n (B n)

end ExplicitAbelianVarieties
