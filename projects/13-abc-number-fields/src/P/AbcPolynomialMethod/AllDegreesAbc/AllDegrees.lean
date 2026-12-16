import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField IsDedekindDomain Module

def cfInProof (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def sizeMvPolynomial (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + cfInProof F)

def AbcStatementRelativeInequalityAt_4 (A : ℕ → ℕ) : Prop := ∀ n d : ℕ, AbcStatement.RelativeInequalityAt d (1 / (n + 1)) (A n)

def heightOneSpectrumIntValuation_2 {F : Type} [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : v.intValuation (MvPolynomial.eval ![a, b] G) < max (v.intValuation a)
        (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end Arithmetic.AllDegreesForm
