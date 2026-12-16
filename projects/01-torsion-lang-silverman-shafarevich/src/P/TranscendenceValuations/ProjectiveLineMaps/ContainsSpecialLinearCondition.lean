import P.TranscendenceValuations.ProjectiveLineMaps.ProjectiveLineEndomorphism

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

def inlInr_37 {K : Type} [Field K] {r : ℕ} (y : Fin r ⊕ Fin r → K) (σ : Equiv.Perm (Fin r ⊕ Fin r)) : K :=
  ∏ i, (y (σ (.inl i)) - y (σ (.inr i)))

def ioiInl {K : Type} [Field K] {r : ℕ} (y : Fin r ⊕ Fin r → K) (σ : Equiv.Perm (Fin r ⊕ Fin r)) : K :=
  (∏ i, ∏ j ∈ Finset.Ioi i, (y (σ (.inl j)) - y (σ (.inl i)))) *
    ∏ i, ∏ j ∈ Finset.Ioi i, (y (σ (.inr j)) - y (σ (.inr i)))

def MvPolynomialNumberFieldCondition (r : ℕ) : Prop :=
  ∃ (Θ : MvPolynomial (Fin r ⊕ Fin r) ℤ) (C : ℝ) (B : ℕ), Θ ≠ 0 ∧
    ∀ (K : Type) [Field K] [NumberField K] (y : Fin r ⊕ Fin r → K), Function.Injective y →
      MvPolynomial.aeval y Θ ≠ 0 →
        Height.logHeight (inlInr_37 y) / (Module.finrank ℚ K : ℝ) ≤
          13 / (2 * (r : ℝ)) * (Height.logHeight (ioiInl y) / (Module.finrank ℚ K : ℝ)) +
            C * Real.log (2 * (Module.finrank ℚ K : ℝ)) ^ B *
              (1 + Real.log |((NumberField.discr K : ℤ) : ℝ)| / (Module.finrank ℚ K : ℝ))

def ContainsSpecialLinearCondition_14 (de : ℕ) : Prop := 2 ≤ de → (∀ r, 16 ≤ r → MvPolynomialNumberFieldCondition r) → ContainsSpecialLinearImpl de

end ProjectiveLineDynamics
