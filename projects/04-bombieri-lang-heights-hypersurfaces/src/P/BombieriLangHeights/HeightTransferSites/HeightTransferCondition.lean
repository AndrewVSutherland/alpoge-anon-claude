import P.BombieriLangHeights.HeightTransferSites.Site
import P.EffectiveFunctionFields.DivisorialForms.AvoidsCenters
import P.DiophantineApplications.AbcStatementSettings.Pair

noncomputable section

namespace Arithmetic.HeightTransfer

open MvPolynomial NumberField Module Height AbcStatement V.SchemeSetting V.EffectiveForm

variable (G G' : ℕ → ℕ)

def PairMvPolynomialCondition_7 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    ((P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, AlgOfSize g (P.x ∘ T) (P.x b)) ∧ ∀ j, Bounded g (P.g j)) ∧
      m + k + N ≤ g ∧ ∀ i, QuotOfSize g P.x (f i / P.matrixDet (P.x ∘ T) ^ m)) →
    (∀ i (O : ValuationSubring P.K) (b : Fin (P.M + 1)), IsDivisorial ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
      ∃ u : Fin P.n → P.K, P.matrixDet u ≠ 0 ∧ f i / (P.x b ^ k * P.matrixDet u ^ m) ∈ O ∧
        ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)) →
    (∀ i, Bounded g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (G (g + finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.heightOneSpectrumValuation y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G (g + finrank ℚ F))

def CharZeroInjectiveCondition_3 : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X : MilnorWood.TupleHeightInequality.LocMeasureCondition d), g ≤ s ∧ G^[9] s ≤ G' g ∧
    X.FamImpl s X.y ∧ Specialises X.y y ∧ ¬ Exceptional (G^[9] s) (y ∘ X.T)

def PrimeCharPCondition : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (M + 1) → F), M + 2 ≤ g → y 0 = 1 →
  ∃ (s : ℕ) (X : Site M), g ≤ s ∧ G^[9] s ≤ G' g ∧ X.CardNatAbsCondition s ∧ Specialises X.x y ∧ ¬ Exceptional (G^[9] s) (y ∘ X.T)

def MvPolynomialDataCondition_20 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : Site M) (q : X.K), Data g B e p → X.CardNatAbsCondition g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → AlgOfSize g (X.x ∘ X.T) q → (∀ i, X.WittVectorMvPolynomialCondition B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises X.x y →
    Exceptional (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * (count B e y + Real.log |(discr F : ℝ)|) + (k + 1) * logHeight y + G (g + finrank ℚ F)

def MvPolynomialDataCondition_15 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : Site M) (q : X.K), Data g B e p → X.CardNatAbsCondition g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.WittVectorMvPolynomialCondition B m k (aeval X.x (p i) * q)) →
    ∃ (L : ℕ) (q' : X.K), 0 < L ∧ L ≤ G g ∧ q' ≠ 0 ∧ AlgOfSize (G g) (X.x ∘ X.T) q' ∧
      ∀ i, X.WittVectorMvPolynomialCondition B (m * L) ((k + 1) * L) (aeval X.x (p i) ^ L * q')

def AbcRelativeFixedDegreeCondition : Prop := ∀ G G', CharZeroInjectiveCondition_3 G G' → PrimeCharPCondition G G'
def LiftConeCondition_2 : Prop := ∀ G₀ G G' : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → Lift G G' → SizeCalculus.ModelCondition G → PairMvPolynomialCondition_7 G₀ → MvPolynomialDataCondition_20 G'
def LiftConeCondition : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → MilnorWood.Cone.AlgOfSizeCondition_2 G → MvPolynomialDataCondition_15 G'
def LiftValuationConditionCondition_4 : Prop := ∀ G G', Lift G G' → MvPolynomialDataCondition_20 G → MvPolynomialDataCondition_15 G → MvPolynomialDataCondition_7 G'
def HeightTransferCondition : Prop := ∀ G G₁ G', ValuationCondition G → Lift G₁ G' → SizeCalculus.ModelCondition G → PrimeCharPCondition G G₁ → MvPolynomialDataCondition_7 G →
  MvPolynomialDataCondition_5 G'

end Arithmetic.HeightTransfer
