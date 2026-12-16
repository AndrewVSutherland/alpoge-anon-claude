module
public import P.DiophantineApplications.CurveFunctionFields.IsModel

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial

abbrev MvPolynomialCarrier_4 (n : ℕ) : Type := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℚ

def supportInProof {F : Type} [CommRing F] (n : ℕ) (G : F[X][X]) : Fin (n + 1) × Fin (n + 1) → F :=
  fun p => (G.coeff p.2).coeff p.1

def MvPolynomialAevalCondition_28 {F : Type} [Field F] [CharZero F] {n : ℕ} (I : Ideal (MvPolynomialCarrier_4 n)) (f : MvPolynomialCarrier_4 n)
    (ρ : Fin (n + 1) × Fin (n + 1) → F) : Prop :=
  (∀ p ∈ I, MvPolynomial.aeval ρ p = 0) ∧ MvPolynomial.aeval ρ f ≠ 0

abbrev AlgebraicClosureFractionRingCarrier {n : ℕ} (℘ : Ideal (MvPolynomialCarrier_4 n)) [℘.IsPrime] : Type := FractionRing (MvPolynomialCarrier_4 n ⧸ ℘)

def algebraMapIdeal_2 {n : ℕ} (℘ : Ideal (MvPolynomialCarrier_4 n)) [℘.IsPrime] : (AlgebraicClosureFractionRingCarrier ℘)[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1),
    C (C (algebraMap (MvPolynomialCarrier_4 n ⧸ ℘) (AlgebraicClosureFractionRingCarrier ℘) (Ideal.Quotient.mk ℘ (MvPolynomial.X p)))) *
      C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

end Arithmetic.CurveFunctionFields
