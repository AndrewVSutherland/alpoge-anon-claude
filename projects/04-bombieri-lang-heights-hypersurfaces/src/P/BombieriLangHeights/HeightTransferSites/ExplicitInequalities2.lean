import P.BombieriLangHeights.HeightTransferSites.Site

noncomputable section

namespace Arithmetic.TwoTopTheory

open MvPolynomial NumberField Module Height V.SchemeSetting V.EffectiveForm HeightTransfer

variable {M : ℕ}

def matrixDependent (X : Site M) (u : Fin X.n → X.K) : X.K := (Matrix.of fun i j => X.D j (u i)).det

def RegularImpl (X : Site M) (m : ℕ) (f : X.K) : Prop := ∀ O : ValuationSubring X.K, IsDivisorial ℚ X.n O →
  ∃ u : Fin X.n → X.K, (∀ l, u l ∈ O) ∧ matrixDependent X u ≠ 0 ∧ f / matrixDependent X u ^ m ∈ O

def ContainsSpecialLinearImpl (X : Site M) (m : ℕ) : Prop := ∃ q : X.K, q ≠ 0 ∧ ∀ i, RegularImpl X m (X.x i * q)

def degreeLeFinrank (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ) (F : Type) [Field F] :
    Set (Fin (M + 1) → F) := {z | z 0 = 1 ∧ (∀ P ∈ E, aeval z P = 0) ∧ aeval z ρ ≠ 0}

variable (G : ℕ → ℕ)

def MvPolynomialDataCondition_4 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : Site M) (q : X.K), Data g B e p → X.CardNatAbsCondition g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.WittVectorMvPolynomialCondition B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y →
    Exceptional (G g) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤ m * count B e y +
      (k + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def MvPolynomialBoundedDegreeCondition_20 : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ),
  M ≤ g → (∀ P ∈ E, Bounded g P) → (∀ (F : Type) [Field F] [NumberField F], (degreeLeFinrank E ρ F).Finite) →
  (∀ X : Site M, 2 ≤ X.n → X.x ∈ degreeLeFinrank E ρ X.K → ∃ m ≤ g, ContainsSpecialLinearImpl X m) →
  ∀ (F : Type) [Field F] [NumberField F], ∀ y ∈ degreeLeFinrank E ρ F,
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def ExplicitInequalitiesImpl : Prop := (MvPolynomialDataCondition_4 fun g => ack 18 (g + 5)) ∧ MvPolynomialBoundedDegreeCondition_20 fun g => ack 20 (g + 5)

end Arithmetic.TwoTopTheory
