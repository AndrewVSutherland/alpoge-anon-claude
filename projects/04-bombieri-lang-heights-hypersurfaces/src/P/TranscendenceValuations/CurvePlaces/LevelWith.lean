import P.ArithmeticHyperbolicity.HyperbolicCones.Value
import P.ArithmeticHyperbolicity.HyperbolicCones.Chain

noncomputable section

namespace Arithmetic.ProjectiveHeights

open MvPolynomial NumberField Module Height V.SchemeSetting V.EffectiveForm HeightTransfer Hyperbolic Brody

def zerosAt {M : ℕ} {R : Type} [CommRing R] (θ : R) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)) :
    Set (Fin (M + 1) → R) := {y | y ≠ 0 ∧ ∀ P ∈ E, value θ y P = 0}

variable (G : ℕ → ℕ)

def LevelWith : Prop := ∀ (g M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : Site M)
  (f : Fin (X.n + 1) → X.K), Data g B e ![] → X.CardNatAbsCondition g → 0 < m → m ≤ g → (∃ j, aeval X.x (B j) ≠ 0) →
  (∀ i, X.WittVectorMvPolynomialCondition B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def GeneralWith : Prop := ∀ (g M : ℕ) (X : Site M), M ≤ g → X.CardNatAbsCondition g → IsGeneralType ℚ X.K X.n →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def SpecialWith : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 →
  logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : Site M, 0 < X.n ∧ X.CardNatAbsCondition (G g) ∧
    Specialises X.x y ∧ (∀ ρ, Bounded g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ IsGeneralType ℚ X.K X.n

def HyperbolicWith : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)), M ≤ g →
  (∀ P ∈ E, ∃ a, IsForm g a P) → ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : F), Exceptional g ![θ] →
    ∀ y ∈ zerosAt θ E, (NoEntireCurve (zerosAt (σ θ) E) ∨ ∃ (s a : ℕ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ),
      IsForm s a h ∧ value θ y h ≠ 0 ∧ HyperbolicModulo (zerosAt (σ θ) E) {x | value (σ θ) x h = 0}) →
      logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def Level : Prop := LevelWith fun g => ack 19 (g + 5)

def General : Prop := GeneralWith fun g => ack 19 (g + 5)

def Special : Prop := SpecialWith fun g => ack 21 (g + 5)

def Hyperbolic : Prop := HyperbolicWith fun g => ack 21 (g + 6)

end Arithmetic.ProjectiveHeights
