module
public import P.BombieriLangHeights.AmpleCotangent.Subst

@[expose] public section

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open MvPolynomial

abbrev ArithmeticCarrier_6 (q N : ℕ) : Type := {μ : Fin q → Fin (N + 1) // ∑ i, (μ i : ℕ) = N}

def ArithmeticCarrier_6.finsuppEquivFunOnFinite_4 {q N : ℕ} (μ : ArithmeticCarrier_6 q N) : Fin q →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (μ.1 i : ℕ)

def matrixInProof_217 {K : Type} [CommRing K] {q N : ℕ} (e : ArithmeticCarrier_6 q N → MvPolynomial (Fin q) K) :
    Matrix (ArithmeticCarrier_6 q N) (ArithmeticCarrier_6 q N) K :=
  Matrix.of fun μ k => (e k).coeff μ.finsuppEquivFunOnFinite_4

def l1InProof {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ∑ μ ∈ p.support, v (p.coeff μ)

def supportCoeff_5 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) (p : MvPolynomial σ K) : ℝ :=
  ⨆ μ : p.support, v (p.coeff μ)

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
