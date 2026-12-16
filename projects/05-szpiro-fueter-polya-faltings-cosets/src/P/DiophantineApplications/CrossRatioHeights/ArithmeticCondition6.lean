module
public import P.DiophantineApplications.CrossRatioHeights.SupportCoeff
public import P.DiophantineApplications.CrossRatioHeights.EncardCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def EvalMvPolynomialCondition_3 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (i : ℕ) (x : Fin 2 → F) (e : Fin 2),
    eval x (f.mvPolynomialInProof_90 i e) = (f.lift^[i] x) e

def MvPolynomialIsHomogeneousCondition_86 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (i : ℕ) (e : Fin 2), (f.mvPolynomialInProof_90 i e).IsHomogeneous (δ ^ i)

def AlgebraicClosureAevalCondition_3 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (i : ℕ) (x : Fin 2 → AlgebraicClosure F),
    (∀ e, aeval x (f.mvPolynomialInProof_90 i e) = 0) → x = 0

def MvPolynomialIsHomogeneousCondition_71 : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D D' : ℕ), U.IsHomogeneous D → V.IsHomogeneous D' →
    (∀ x : Fin 2 → AlgebraicClosure F, aeval x U = 0 → aeval x V = 0 → x = 0) → IsRelPrime U V

def MvPolynomialIsHomogeneousCondition_87 : Prop :=
  ∀ (F : Type) [Field F] (U V : MvPolynomial (Fin 2) F) (D m n : ℕ) (A : Fin n → MvPolynomial (Fin 2) F),
    U.IsHomogeneous D → V.IsHomogeneous D → IsRelPrime U V → m < D → (∀ a, (A a).IsHomogeneous m) →
      ∑ a, A a * U ^ (a : ℕ) * V ^ (n - 1 - a) = 0 → ∀ a, A a = 0

def MvPolynomialIsHomogeneousCondition_103 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (j : ℕ) (a : Fin j → Fin δ), 1 ≤ δ →
    (f.mvPolynomialInProof_610 j a).IsHomogeneous (δ ^ j - 1)

def ArithmeticCondition_653 : Prop := MvPolynomialIsHomogeneousCondition_86 → MvPolynomialIsHomogeneousCondition_103

def LinearIndependentMvPolynomial_3 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (j : ℕ), 1 ≤ δ → LinearIndependent F (f.mvPolynomialInProof_610 j)

def ArithmeticCondition_633 : Prop :=
  MvPolynomialIsHomogeneousCondition_86 → AlgebraicClosureAevalCondition_3 → MvPolynomialIsHomogeneousCondition_71 → MvPolynomialIsHomogeneousCondition_87 → MvPolynomialIsHomogeneousCondition_103 →
    LinearIndependentMvPolynomial_3

def MvPolynomialIsHomogeneousCondition_99 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (P : MvPolynomial (Fin 2) F) (x : Fin (n + 1) → Fin 2 → F),
    P.IsHomogeneous n → FormCondition x → (∀ b, eval (x b) P = 0) → P = 0

def MvPolynomialIsHomogeneousCondition_106 : Prop :=
  ∀ (F : Type) [Field F] (k : ℕ) (s : Fin k → MvPolynomial (Fin 2) F) (x : Fin k → Fin 2 → F), 1 ≤ k →
    (∀ a, (s a).IsHomogeneous (k - 1)) → LinearIndependent F s → FormCondition x →
      (Matrix.of fun a b => eval (x b) (s a)).det ≠ 0

def ArithmeticCondition_648 : Prop := MvPolynomialIsHomogeneousCondition_99 → MvPolynomialIsHomogeneousCondition_106

end Arithmetic.PreperiodicPoints
