module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent
public import P.AbcPolynomialMethod.AbcStatements.Tower

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open AbcStatement NumberField Height MvPolynomial Arithmetic.V.EffectiveForm

def MvPolynomialCardCondition_45 (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded (2 ^ 2 ^ g) (ρ i)) → ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), TangentImpl ρ x v →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, matrixDet_3 x v (a w) ≠ 0) → (∀ w, matrixDet_3 x v (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def TowerCondition_6 : Prop := MvPolynomialCardCondition_45 fun g => tower 3 (10 ^ 15 * (g + 1) ^ 5)

def TowerCondition_8 : Prop :=
  UnivGcdCondition_2 (fun g => tower 3 (10 ^ 18 * (g + 1) ^ 10)) fun g => tower 4 (10 ^ 18 * (g + 1) ^ 10)

end Arithmetic.V.GrowthSteps
