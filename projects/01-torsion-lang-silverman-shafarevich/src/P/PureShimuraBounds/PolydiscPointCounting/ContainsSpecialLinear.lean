import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds
open MvPolynomial

def ContainsSpecialLinearImpl (R : ℕ) : Prop := 65536 ≤ R
def A (k R : ℕ) : ℕ := (ack 6)^[k] R
structure submoduleCompletion (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ R, A 9 R ≤ F R
def casesZero (F : ℕ → ℕ) : ℕ → ℕ := F^[99]
def mvPolynomialPolynomial (F : ℕ → ℕ) (R : ℕ) : ℕ := F^[F R] R

def IsAlgebraicSubringCondition {K : Type} [CommRing K] (R : ℕ) (z : K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0
def matrixInProof_9 {σ K : Type} [CommRing K] (R : ℕ) (P : MvPolynomial σ K) : Prop := P.totalDegree ≤ R ∧ ∀ m, IsAlgebraicSubringCondition R (P.coeff m)

class LstSubgroupCondition (K α : Type) where
  ι : Type
  [fin : Fintype ι]
  e : α ≃ (ι → K)
attribute [instance] LstSubgroupCondition.fin
instance (K : Type) : LstSubgroupCondition K K := ⟨Unit, (Equiv.funUnique Unit K).symm⟩
instance : LstSubgroupCondition ℝ ℂ := ⟨Fin 2, Complex.equivRealProd.trans (finTwoArrowEquiv ℝ).symm⟩
instance (K : Type) : LstSubgroupCondition K Unit := ⟨Empty, Equiv.ofUnique _ _⟩
instance (K α β : Type) [a : LstSubgroupCondition K α] [b : LstSubgroupCondition K β] : LstSubgroupCondition K (α × β) :=
  ⟨a.ι ⊕ b.ι, (a.e.prodCongr b.e).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm⟩
instance (K σ α : Type) [Fintype σ] [a : LstSubgroupCondition K α] : LstSubgroupCondition K (σ → α) :=
  ⟨σ × a.ι, (Equiv.arrowCongr (.refl σ) a.e).trans (Equiv.curry _ _ _).symm⟩
instance (K σ τ α : Type) [Fintype σ] [Fintype τ] [LstSubgroupCondition K α] : LstSubgroupCondition K (Matrix σ τ α) := inferInstanceAs (LstSubgroupCondition K (σ → τ → α))
def contDiffAtEqFderiv (K α : Type) [LstSubgroupCondition K α] : ℕ := Fintype.card (LstSubgroupCondition.ι K α)

structure intermediateFieldInProof (K : Type) where
  W : Type
  r : W → K → K → Prop
def intermediateFieldInProof_2 : intermediateFieldInProof ℂ := ⟨Unit, fun _ x y => x = y⟩
def intermediateFieldInProof_9 : intermediateFieldInProof ℝ := ⟨Unit, fun _ x y => x ≤ y⟩
def intermediateFieldInProof_21 : intermediateFieldInProof ℂ := ⟨{O : ValuationSubring ℂ // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩

section
variable {K : Type} [Field K] (T : intermediateFieldInProof K) {α β : Type} [LstSubgroupCondition K α] [LstSubgroupCondition K β] (R : ℕ)
def ev (a : α) (P : MvPolynomial (LstSubgroupCondition.ι K α) K) : K := eval (LstSubgroupCondition.e a) P
def Eqv (w : T.W) (a : α) (w' : T.W) (a' : α) : Prop :=
  ∀ P Q, matrixInProof_9 R P → matrixInProof_9 R Q → (T.r w (ev a P) (ev a Q) ↔ T.r w' (ev a' P) (ev a' Q))
def EqvAddSubmonoidCondition (S : T.W → α → Prop) : Prop := ∀ w a w' a', Eqv T R w a w' a' → S w a → S w' a'
variable (K)
def addSubmonoidInProof (f : α → β) : Prop := ∀ j, ∃ P, matrixInProof_9 R P ∧ ∀ a, LstSubgroupCondition.e (K := K) (f a) j = ev a P
def MvPolynomialMatrixCondition (b : β) : Prop := ∀ j, IsAlgebraicSubringCondition R (LstSubgroupCondition.e (K := K) b j)
def SubmoduleMatrixCondition (a : α) (b : β) : Prop := ∀ j, ∃ P : MvPolynomial (LstSubgroupCondition.ι K (α × K)) K, matrixInProof_9 R P ∧
  ev (a, LstSubgroupCondition.e (K := K) b j) P = 0 ∧ ∃ t : K, ev (a, t) P ≠ 0
end
abbrev ElimCardValuationSubringCondition {α : Type} [LstSubgroupCondition ℂ α] (R : ℕ) (S : α → Prop) : Prop := EqvAddSubmonoidCondition intermediateFieldInProof_2 R fun _ => S
abbrev elimCard {α : Type} [LstSubgroupCondition ℝ α] (R : ℕ) (S : α → Prop) : Prop := EqvAddSubmonoidCondition intermediateFieldInProof_9 R fun _ => S
abbrev IntermediateFieldValuationSubring {α : Type} [LstSubgroupCondition ℂ α] (R : ℕ) (S : ValuationSubring ℂ → α → Prop) : Prop := EqvAddSubmonoidCondition intermediateFieldInProof_21 R fun O => S O.1
def Ab (b : ℕ) (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∀ p : ℕ, p.Prime → b < p → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def HsImpl {σ : Type} (k : IntermediateField ℚ ℂ) (η : ℝ) (x : σ → ℂ) : Prop := FiniteDimensional ℚ k ∧ 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧
  ∀ i : Option σ, s * i.elim 1 x ∈ k ∧ IsIntegral ℤ (s * i.elim 1 x) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ (s * i.elim 1 x)‖ ≤ Real.exp η

end PureShimuraBounds
