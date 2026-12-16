module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ArithmeticConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.SuperellipticCurves.Frame.ModelValuationSubringFieldAdjoinData
open Polynomial NumberField Height Module

abbrev mvPolynomialInProof_455 (M : ℕ) := MvPolynomial (Fin M) ℚ

abbrev subalgebraOpens (M n : ℕ) := MvPolynomial (Fin n) (mvPolynomialInProof_455 M)

abbrev GeneratesIsAffineOpenCondition (M n : ℕ) := MvPolynomial (Fin n) (subalgebraOpens M n)

def polynomialMvPolynomial_28 (M : ℕ) : (mvPolynomialInProof_455 M)[X] := X ^ M + ∑ i : Fin M, C (MvPolynomial.X i) * X ^ (i : ℕ)

def arithmeticFrame {F : Type} [Field F] {M : ℕ} (b : Fin M → F) : F[X] := X ^ M + ∑ i : Fin M, C (b i) * X ^ (i : ℕ)

def mvPolynomialInProof_630 (M : ℕ) : mvPolynomialInProof_455 M := resultant (polynomialMvPolynomial_28 M) (derivative (polynomialMvPolynomial_28 M))

def mvPolynomialInProof_984 {M n : ℕ} (i : Fin n) : GeneratesIsAffineOpenCondition M n := MvPolynomial.C (MvPolynomial.X i)

def mvPolynomialInProof_74 {M n : ℕ} (i : Fin n) : GeneratesIsAffineOpenCondition M n := MvPolynomial.X i

def idealInProof_54 (M n N : ℕ) : Ideal (GeneratesIsAffineOpenCondition M n) :=
  Ideal.span (Set.range fun i : Fin n =>
    mvPolynomialInProof_74 i ^ N - ((polynomialMvPolynomial_28 M).map (algebraMap (mvPolynomialInProof_455 M) (GeneratesIsAffineOpenCondition M n))).eval (mvPolynomialInProof_984 i))

section Eval
variable {F : Type} [Field F] [CharZero F] {M n : ℕ}

def mvPolynomialInProof_560 (b : Fin M → F) : mvPolynomialInProof_455 M →+* F := MvPolynomial.eval₂Hom (algebraMap ℚ F) b

def mvPolynomialSubfield_3 (b : Fin M → F) (t : Fin n → F) : subalgebraOpens M n →+* F := MvPolynomial.eval₂Hom (mvPolynomialInProof_560 b) t

def mvPolynomialEval_40 (b : Fin M → F) (t y : Fin n → F) : GeneratesIsAffineOpenCondition M n →+* F := MvPolynomial.eval₂Hom (mvPolynomialSubfield_3 b t) y

end Eval

def ValuationIdentityEvalTaylorCondition {F : Type} [Field F] [NumberField F] {M n : ℕ} (N : ℕ) (C₁ ε C : ℝ) (b : Fin M → F)
    (t y : Fin n → F) : Prop :=
  valuationIdentity_5 N M * ∑ i, evalTaylor (arithmeticFrame b) (t i) ≤
    C₁ * (∑ j, logHeight₁ (b j) + n * finrank ℚ F) +
      ε * (∑ j, logHeight₁ (b j) + ∑ i, logHeight₁ (t i) + ∑ i, logHeight₁ (y i)) +
        C * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic.SuperellipticCurves.Frame.ModelValuationSubringFieldAdjoinData
