import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt

section

noncomputable section
namespace Arithmetic.SuperellipticImpl
open NumberField IsDedekindDomain Module Polynomial AbcStatement

section
variable {F : Type} [Field F] [NumberField F]

def l1InProof (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def logDiscr_14 : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

end

def HyperbolicImpl (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def HyperbolicNumberFieldCondition (m d : ℕ) (C : ℝ) : Prop := ∀ N, HyperbolicImpl N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f →
      f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * logDiscr_14 F + 200 * m ^ 2 * (l1InProof f + 1) + C

def LeadInlCarrier : Prop := ∀ m d, ∃ C, HyperbolicNumberFieldCondition m d C

end Arithmetic.SuperellipticImpl
