import P.TranscendenceValuations.CurvePlaces.LevelWith
import P.BombieriLangHeights.HeightTransferSites.LiftCondition
import P.BombieriLangHeights.HeightTransferSites.ExplicitInequalities2
import P.BombieriLangHeights.SearchProcedures.IsAdmissible

noncomputable section

namespace Arithmetic.ProjectiveHeights

open MvPolynomial NumberField Module Height V.SchemeSetting V.EffectiveForm HeightTransfer Hyperbolic Brody

def MvPolynomialAlgebraicIndependent : Prop := ∀ (M r m : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : Site M) (f : Fin (X.n + 1) → X.K),
  0 < X.n → 0 < m → (∀ i, X.WittVectorMvPolynomialCondition B m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) →
    IsClosedIsOpenCondition X B ((X.n * m) ^ X.n)

def CoeffCondition (m₀ : ℕ → ℕ) : Prop := ∀ (M : ℕ) (X : Site M), 0 < X.n → SearchHeights.CharZeroIntermediateFieldCondition X.K →
  ∃ f : Fin (X.n + 1) → X.K, (∀ i, TwoTopTheory.RegularImpl X (m₀ X.n) (f i)) ∧
    AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def IsGeneralTypeSearchHeightsCondition : Prop := ∀ (M : ℕ) (X : Site M), IsGeneralType ℚ X.K X.n → SearchHeights.CharZeroIntermediateFieldCondition X.K

def SearchHeightsCondition : Prop := CharZeroHasTrdegCondition_3 → CharZeroSubalgebraCondition → SearchHeights.NumberFieldCharZeroCondition_6 → IsGeneralTypeSearchHeightsCondition

def FamGenCondition (G : ℕ → ℕ) : Prop := ∀ g M : ℕ, M ≤ g → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F),
  y 0 = 1 → logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨ ∃ X : Site M, 0 < X.n ∧
    X.CardNatAbsCondition (G g) ∧ Specialises X.x y ∧ (∀ ρ, Bounded g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ SearchHeights.CharZeroIntermediateFieldCondition X.K

def IntermediateFieldNumberField_5 : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N), NoEntireCurve S → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → SearchHeights.CharZeroIntermediateFieldCondition (IntermediateField.adjoin k (Set.range y))

def SearchHeightsCondition_2 : Prop := HasTrdegFunctionFieldCondition → SearchHeights.NumberFieldCharZeroCondition_6 → IntermediateFieldNumberField_5

def LogLiftCondition : Prop := SearchHeights.NumberFieldCharZeroCondition_6 → SearchHeights.IntermediateFieldNumberField_2 → IntermediateFieldNumberField_5 →
  ∀ G, FamGenCondition G → HyperbolicWith fun g => G (g + 1)

end Arithmetic.ProjectiveHeights
