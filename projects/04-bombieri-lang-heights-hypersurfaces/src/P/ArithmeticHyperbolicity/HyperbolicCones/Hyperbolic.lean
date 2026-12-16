import P.ArithmeticHyperbolicity.HyperbolicCones.Value
import P.ArithmeticHyperbolicity.LogGeneralType.IsLogGeneralType

noncomputable section

namespace Arithmetic.LogarithmicHeights

open MvPolynomial NumberField Module Height V.SchemeSetting V.EffectiveForm HeightTransfer Hyperbolic Brody

def LogIsLogGeneralTypeCondition {M r : ℕ} (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : ℕ) : Prop :=
  Log.IsLogGeneralType (fun j => map (algebraMap ℤ ℚ) (B j)) e X.x X.n

variable (G : ℕ → ℕ)

def GeneralWith : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : Site M),
  Data g B (fun _ => e) ![] → X.CardNatAbsCondition g → (∃ j, aeval X.x (B j) ≠ 0) → LogIsLogGeneralTypeCondition X B e →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y → Exceptional (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def SpecialWith : Prop := ∀ (g M r e : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), Data g B (fun _ => e) ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * count B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : Site M, 0 < X.n ∧ X.CardNatAbsCondition (G g) ∧ Specialises X.x y ∧
        (∀ ρ, Bounded g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ LogIsLogGeneralTypeCondition X B e

def HyperbolicWith : Prop := ∀ (g M r s e a' t : ℕ) (E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ) (a : Fin s → ℕ)
  (B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ) (h : MvPolynomial (Option (Fin (M + 1))) ℤ), M + r ≤ g →
  (∀ i, IsForm g (a i) (E i)) → (∀ j, IsForm g e (B j)) → IsForm t a' h →
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (θ : 𝓞 F), Exceptional g ![(θ : F)] →
    HyperbolicModulo (cone (σ θ) E B) {x | value (σ θ) x h = 0} → ∀ y ∈ cone (θ : F) E B, value (θ : F) y h ≠ 0 →
      logHeight y ≤ G g * boundary (θ : F) B (fun _ => e) y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def General : Prop := GeneralWith fun g => ack 19 (g + 5)

def Special : Prop := SpecialWith fun g => ack 21 (g + 5)

def Hyperbolic : Prop := HyperbolicWith fun g => ack 21 (g + 5)

end Arithmetic.LogarithmicHeights
