import P.ArithmeticHyperbolicity.HyperbolicCones.Hyperbolic
import P.BombieriLangHeights.GeneralTypeModels.IdealCondition

noncomputable section

namespace Arithmetic.LogarithmicHeights

open MvPolynomial NumberField Module Height V.SchemeSetting V.EffectiveForm HeightTransfer Hyperbolic Brody

variable {M r : ℕ}

def AevalCondition (X : Site M) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) ∧ X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O

def subalgebraMvPolynomial (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (O : ValuationSubring X.K) (b : Fin (M + 1)) : Prop :=
  ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1

def AlgebraicIndependentSuccCondition (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) : Prop := ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K),
  (AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0) ∧ ∀ i O b, AevalCondition X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation (f i) ≤ O.valuation (X.addLeCard u) ^ m ∧ (subalgebraMvPolynomial X B O b → ∀ l, O.valuation (u l) = 1)

def MvPolynomialNumberFieldCondition_4 : Prop := ∀ (M r N s d : ℕ) (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (k : Type) [Field k]
  [NumberField k] [Algebra k X.K] (g : Fin s → MvPolynomial (Fin N) k) (x : Fin N → X.K), 0 < X.n →
  Log.IsLogGeneralType g d x X.n → (∀ O b, AevalCondition X O b → subalgebraMvPolynomial X B O b → Log.OffBoundary g d x O) → AlgebraicIndependentSuccCondition X B

def ArithmeticCondition_381 : Prop := NumberFieldCharZeroCondition_2 → MvPolynomialNumberFieldCondition_4

def MvPolynomialIsHomogeneousCondition_70 : Prop := MvPolynomialNumberFieldCondition_4 → ∀ (M r e : ℕ) (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ), 0 < X.n →
  (∀ j, (B j).IsHomogeneous e) → LogIsLogGeneralTypeCondition X B e → AlgebraicIndependentSuccCondition X B

def CoeffCondition (m₀ : ℕ → ℕ) : Prop := ∀ (M r : ℕ) (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  0 < X.n → (∀ j, (B j).IsHomogeneous (e j)) → (∃ j, aeval X.x (B j) ≠ 0) → AlgebraicIndependentSuccCondition X B →
    ∃ f : Fin (X.n + 1) → X.K, (∀ i, X.WittVectorMvPolynomialCondition B (m₀ X.n) 0 (f i)) ∧
      AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0

def FamGenCondition (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ),
  Data g B e ![] → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    logHeight y ≤ G g * count B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ X : Site M, 0 < X.n ∧ X.CardNatAbsCondition (G g) ∧ Specialises X.x y ∧
        (∀ ρ, Bounded g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) ∧ ¬ AlgebraicIndependentSuccCondition X B

def LogLiftCondition : Prop := NumberFieldCharZeroCondition_4 → Log.ModelMvPolynomialCondition → MvPolynomialNumberFieldCondition_4 →
  ∀ G G', Lift G G' → FamGenCondition G → HyperbolicWith G'

end Arithmetic.LogarithmicHeights
