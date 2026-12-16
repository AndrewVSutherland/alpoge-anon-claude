import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework MvPolynomial

abbrev ArithmeticCarrier (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
abbrev ArithmeticCarrier_3 (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def aevalIff_5 : ArithmeticCarrier ι φ s := Sum.inr (Sum.inl ())
def inrInProof (j : Fin s) (f : φ) (a : Fin 4) : ArithmeticCarrier ι φ s := Sum.inr (Sum.inr ((j, f), a))

def mvPolynomialSupport (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2
def mvPolynomialSupport_3 (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)
def traceEqMul (k : ℕ) : ℕ := 1000 * k ^ 8
def mvPolynomialSupport_2 (k : ℕ) : ℕ := 4 * k
def zilberPinkHeightsIdentity (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(mvPolynomialSupport n k : ℝ) * τ l⌉₊
def supportSup (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a
def hom (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (ArithmeticCarrier ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (aevalIff_5 : ArithmeticCarrier ι φ s) (E - Finsupp.weight w a))
    (U.coeff a)
def subgroupInProof_14 (n k : ℕ) : ℝ := (1 / (mvPolynomialSupport n k : ℝ) + mvPolynomialSupport_3 k) / mvPolynomialSupport_2 k
def inlSubgroup (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : ArithmeticCarrier ι φ s → ℝ
  | Sum.inl l => zilberPinkHeightsIdentity n k τ l * subgroupInProof_14 n k
  | Sum.inr (Sum.inl _) => subgroupInProof_14 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (mvPolynomialSupport_2 k : ℝ)), supportSup (zilberPinkHeightsIdentity n k τ) (u j f) * subgroupInProof_14 n k,
      (1 / 4 + mvPolynomialSupport_3 k) / mvPolynomialSupport_2 k, (1 / (mvPolynomialSupport n k : ℝ) + 2 * mvPolynomialSupport_3 k) / mvPolynomialSupport_2 k] : Fin 4 → ℝ) a
def inrAevalIff_2 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / mvPolynomialSupport_2 k
def inrAevalIff (s : ℕ) (j : ℕ) (f : φ) : ArithmeticCarrier ι φ s := if h : j < s then inrInProof ⟨j, h⟩ f 0 else aevalIff_5
def M' [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ := M * ∏ j : Fin s, ∏ f, eval z (u j f)

def logMvPolynomial (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((mvPolynomialSupport n k : ℝ) * Real.log q)⌉₊
def ijImpl (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ := Nat.log q (eval z (u j f)).toNat
def y' (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : ArithmeticCarrier ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ ijImpl q z u j f,
      ((q : ℤ) ^ logMvPolynomial n k q J * (q : ℤ) ^ (ijImpl q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ logMvPolynomial n k q J * (q : ℤ) ^ (ijImpl q z u j f + 1) -
        ((q : ℤ) ^ logMvPolynomial n k q J * (q : ℤ) ^ (ijImpl q z u j f + 1)) % eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a
def e' (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : ArithmeticCarrier ι φ s → ℕ
  | Sum.inl l => logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ l
  | Sum.inr (Sum.inl _) => logMvPolynomial n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![ijImpl q z u j f, logMvPolynomial n k q J * supportSup (zilberPinkHeightsIdentity n k τ) (u j f), ijImpl q z u j f + 1,
      logMvPolynomial n k q J + 1] : Fin 4 → ℕ) a
def mvPolynomialInProof_53 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    ArithmeticCarrier_3 κ φ s → MvPolynomial (ArithmeticCarrier ι φ s) ℤ
  | Sum.inl i => hom (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (u j f)) (u j f) - X (inrInProof j f 0) * X (inrInProof j f 1),
      X (inrInProof j f 2) * X aevalIff_5 + X (inrInProof j f 3) * X (inrInProof j f 0) - 1] : Fin 2 → MvPolynomial (ArithmeticCarrier ι φ s) ℤ) a
end

end Arithmetic.E.ConstantHAbcStatementCondition
