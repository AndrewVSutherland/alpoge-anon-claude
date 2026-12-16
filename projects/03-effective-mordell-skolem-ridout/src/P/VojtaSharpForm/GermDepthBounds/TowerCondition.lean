module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.PairMvPolynomialCondition
public import P.AbcPolynomialMethod.AbcStatements.Tower

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm
open Fintype (card)

def dualNumber_3 {σ ν : Type} (R : ν → MvPolynomial (Option σ) ℤ) (l : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  rename (fun o : Option σ => o.elim (.inr l) .inl) (R l)

def MvPolynomialCardCondition_34 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (n β : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ),
    card σ ≤ n → card ν ≤ 2 ^ β → (∀ l, Bounded (2 ^ β) (R l)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), TangentImpl (dualNumber_3 R) x v →
      Exceptional (e n β (finrank ℚ F)) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDet_3 x v (a w) ≠ 0) → (∀ w, matrixDet_3 x v (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b ≤
          (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (x (.inl i)) + err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def ArithmeticCondition_599 (E : ℕ → ℕ → ℕ) : Prop :=
  MvPolynomialCardCondition_34 (fun n β d => E (n + d) β) fun n β d L => L + E (n + d) β

def towerInProof (a β : ℕ) : ℕ := tower 4 (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1))

def TowerCondition_5 : Prop := ArithmeticCondition_599 towerInProof

def towerInProof_2 (g : ℕ) : ℕ := tower 5 (10 ^ 8 * (g + 1) ^ 3)

def TowerCondition : Prop := EffectiveLogDerivatives.MvPolynomialCardCondition_7 towerInProof_2 towerInProof_2 ∧ EffectiveLogDerivatives.NumberFieldFinrankCondition_79 towerInProof_2 towerInProof_2

end Arithmetic.V.SharpForm
