import P.SmallPlaneModels.PlaneModelReduction.OverModel

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic.D

variable {R : Type*} [CommRing R]

def polynomialInProof_6 (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  MvPolynomial.eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) ![C X, X] G

def rangeCoeff_6 (δ : ℕ) (e : R) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (δ + 1), C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)

def polynomialNatDegree (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : R[X][X] :=
  X ^ (polynomialInProof_6 G).natDegree + ∑ j ∈ Finset.range (polynomialInProof_6 G).natDegree,
    C (rangeCoeff_6 δ e ((polynomialInProof_6 G).coeff j) * rangeCoeff_6 δ e
        (polynomialInProof_6 G).leadingCoeff ^ ((polynomialInProof_6 G).natDegree - 1 - j)) *
      X ^ j

end ExplicitBounds.PlaneModelReduction
