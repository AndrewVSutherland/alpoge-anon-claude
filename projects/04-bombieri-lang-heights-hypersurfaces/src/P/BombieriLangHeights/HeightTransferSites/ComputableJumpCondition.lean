import P.BombieriLangHeights.HeightTransferSites.Site

noncomputable section

namespace Arithmetic.HeightTransfer

open MvPolynomial NumberField Module Height V.EffectiveForm

variable {M r N : ℕ}

def Site.ComputableNumberFieldCondition (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (m k : ℕ) (v : Fin N → X.K) : Prop :=
  ∃ (s : ℕ) (q : X.K), 0 < s ∧ q ≠ 0 ∧ ∀ i, X.WittVectorMvPolynomialCondition B (m * s) (k * s) (v i ^ s * q)

def Site.LogHeightCondition_3 (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (a b : ℕ) (v : Fin N → X.K) : Prop :=
  ∀ t, X.ComputableNumberFieldCondition B (a * t) (b * t + 1) fun i => v i ^ t

def TopologicalSpaceSpaceCondition_2 : Prop := ∀ (M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : Site M)
  (v : Fin N → X.K), (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → X.ComputableNumberFieldCondition B m k v →
    ∃ q ≠ (0 : X.K), ∀ i, X.WittVectorMvPolynomialCondition B (m + 1) (k + (X.n + 1)) (v i * q)

variable (G : ℕ → ℕ)

def MvPolynomialDataCondition_13 : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : Site M), Data g B e p → X.CardNatAbsCondition g → a + b ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → (X.LogHeightCondition_3 B a b fun i => aeval X.x (p i)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y →
    Exceptional (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      (a + 1 / (g + 1) : ℝ) * (count B e y + Real.log |(discr F : ℝ)|) + (b + 1 / (g + 1) : ℝ) * logHeight y +
        G (g + finrank ℚ F)

def MvPolynomialDataCondition_17 : Prop := ∀ (g M r N a b : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ), Data g B e p → a + b ≤ g →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : Site M, 0 < X.n → Specialises X.x y → (∀ ρ, Bounded g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) →
      X.LogHeightCondition_3 B a b fun i => aeval X.x (p i)) →
    logHeight (fun i => aeval y (p i)) ≤ (a + 1 / (g + 1) : ℝ) * (count B e y + Real.log |(discr F : ℝ)|) +
      (b + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F)

def ComputableJumpCondition_2 : Prop := Computable (jump const) ∧ MvPolynomialDataCondition_13 (jump const) ∧ MvPolynomialDataCondition_17 (jump const)

end Arithmetic.HeightTransfer
