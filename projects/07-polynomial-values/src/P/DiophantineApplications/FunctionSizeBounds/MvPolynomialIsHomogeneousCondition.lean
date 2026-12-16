module
public import P.DiophantineApplications.FunctionSizeBounds.MvPolynomialAevalCondition
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields

def MvPolynomialIsHomogeneousCondition_44 : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k),
  H₁.IsHomogeneous n → H₂.IsHomogeneous n →
    (∀ c : k, MvPolynomialAevalCondition_16 (mvPolynomialInProof_177 n v H₁ H₂) (c • v)) ∧
      ∀ w : Fin g → k, MvPolynomialAevalCondition_16 H₁ w → MvPolynomialAevalCondition_16 H₂ w →
        MvPolynomialAevalCondition_16 (mvPolynomialInProof_177 n v H₁ H₂) w

end Arithmetic.CurveFunctionFields
