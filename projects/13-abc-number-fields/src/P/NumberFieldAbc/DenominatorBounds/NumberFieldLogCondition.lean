import P.AbcPolynomialMethod.AllDegreesAbc.AllDegrees

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField IsDedekindDomain Module

def NumberFieldLogCondition : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ cfInProof F ∧
  (∀ B B' : ℕ, B ≤ B' → sizeMvPolynomial B F ≤ sizeMvPolynomial B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ sizeMvPolynomial B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + cfInProof F) ≤ sizeMvPolynomial B F) ∧
  ∀ B c : ℕ, c * sizeMvPolynomial B F ≤ sizeMvPolynomial (c * B) F

end Arithmetic.AllDegreesForm
