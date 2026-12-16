module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

@[expose] public section

noncomputable section
namespace Arithmetic.AdditivePointCondition_2
open Module MvPolynomial
variable {F : Type} [Field F] {M : ℕ}

def lift (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Fin (M + 1) → F) : Fin (M + 1) → F :=
  fun l => eval x (f l)
def LiftRepCondition (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x y : Projectivization F (Fin (M + 1) → F)) : Prop :=
  ∃ c : F, c ≠ 0 ∧ lift f x.rep = c • y.rep
def GeneratesInProof (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (q β : ℕ)
    (P : Set (Projectivization F (Fin (M + 1) → F))) : Prop :=
  ∃ A : Fin (M + 1) → Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ j l, (A j l).IsHomogeneous (β - q)) ∧
    ∀ x ∈ P, ∀ j, x.rep j ^ β = ∑ l, eval x.rep (A j l * f l)
def LiftCondition_2 (f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F) (x : Projectivization F (Fin (M + 1) → F)) :
    Prop := ∃ (i j : ℕ) (c : F), i < j ∧ (lift f)^[j] x.rep = c • (lift f)^[i] x.rep

def NumberFieldFinrankCondition_265 (d : ℕ) : Prop := ∀ M q β : ℕ, 2 ≤ q → q ≤ β → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      ∀ P : Set (Projectivization F (Fin (M + 1) → F)), P.Finite → (∀ x ∈ P, ∃ y ∈ P, LiftRepCondition f x y) →
        GeneratesInProof f q β P → P.ncard ≤ B

def ArithmeticCondition_620 : Prop := ∀ d, NumberFieldFinrankCondition_265 d

def NumberFieldFinrankCondition_338 : Prop := ∀ N q d : ℕ, 2 ≤ q → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (N + 1) → MvPolynomial (Fin (N + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      (∀ x : Fin (N + 1) → AlgebraicClosure F, (∀ l, aeval x (f l) = 0) → x = 0) →
        {x | LiftCondition_2 f x}.encard ≤ B

def NumberFieldFinrankCondition_222 : Prop := ∀ M q β d : ℕ, 2 ≤ q → q ≤ β → ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) F, (∀ l, (f l).IsHomogeneous q) →
      ∀ (G : Type) [AddCommGroup G] (ι : G → Projectivization F (Fin (M + 1) → F)) (n : ℤ), Function.Injective ι →
        (∀ g, LiftRepCondition f (ι g) (ι (n • g))) → GeneratesInProof f q β (Set.range ι) → {g : G | IsOfFinAddOrder g}.encard ≤ B

def CharZeroMvPolynomialCondition_78 : Prop := ∀ N q : ℕ, 1 ≤ q → ∃ β, q ≤ β ∧ ∀ (F : Type) [Field F] [CharZero F]
  (f : Fin (N + 1) → MvPolynomial (Fin (N + 1)) F), (∀ l, (f l).IsHomogeneous q) →
    (∀ x : Fin (N + 1) → AlgebraicClosure F, (∀ l, aeval x (f l) = 0) → x = 0) → GeneratesInProof f q β Set.univ
def ArithmeticConditionCondition_121 : Prop := NumberFieldFinrankCondition_265 1 → ArithmeticCondition_620
def ArithmeticConditionCondition_113 : Prop := CharZeroMvPolynomialCondition_78 → ArithmeticCondition_620 → NumberFieldFinrankCondition_338
def ArithmeticConditionCondition_120 : Prop := ArithmeticCondition_620 → NumberFieldFinrankCondition_222

end Arithmetic.AdditivePointCondition_2
