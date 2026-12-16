import P.ArithmeticHyperbolicity.HyperbolicCones.LiftCondition
import P.EffectiveFunctionFields.DivisorialForms.AvoidsCenters
import P.BombieriLangHeights.HeightTransferSites.ComputableJumpCondition

noncomputable section

namespace Arithmetic.Brody

open MvPolynomial NumberField Module Height V V.EffectiveForm HeightTransfer Hyperbolic MilnorWood.Cone MilnorWood.TupleHeightInequality

variable {M r : ℕ}

def IsClosedIsOpenCondition (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (v : ℕ) : Prop := ∀ L : ℕ,
  ∃ (m i t : ℕ) (f : Fin t → X.K), L * (i + 1) ≤ m ∧ LinearIndependent ℚ f ∧ (∀ a, X.WittVectorMvPolynomialCondition B m i (f a)) ∧
    m ^ X.n ≤ v * t

def FormsNcardCondition (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (u : ℕ) : Prop := ∃ a : ℕ,
  ∀ (m i t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f → (∀ a, X.WittVectorMvPolynomialCondition B m i (f a)) → t ≤ u * (m + i + a) ^ X.n

def IntermediateFieldIsAlgebraic_3 (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (c : ℝ) : Prop :=
  ∃ (k : IntermediateField ℚ X.K) (σ : k →+* ℂ), Algebra.IsAlgebraic ℚ k ∧ CharZeroCondition {y : Space (M + 1) | y ≠ 0 ∧
    (∀ (ρ : MvPolynomial (Fin (M + 1)) k) (e : ℕ), ρ.IsHomogeneous e → aeval X.x ρ = 0 → eval₂ σ y ρ = 0) ∧
      ∃ j, aeval y (B j) ≠ 0} c

def IsIntegralUpdateConditionCondition {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (e : ℕ) (f : K) : Prop :=
  IsIntegral (ring τ) f ∧ ∀ l O, UpdateCondition_2 τ l O → f / τ l ^ e ∈ O

def NumberFieldPrimeCondition_19 : Prop := ∀ (n : ℕ) (X : submoduleInProof_4 n), ∃ a : ℕ, ∀ (e t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f →
  (∀ i, IsIntegralUpdateConditionCondition X.τ e (f i)) → t ≤ finrank (IntermediateField.adjoin ℚ (Set.range X.τ)) X.K * (e + a) ^ n

def DegSubSummableDegData : Prop := ∀ (g M : ℕ) (X : Site M), X.CardNatAbsCondition g →
  finrank (IntermediateField.adjoin ℚ (Set.range (X.x ∘ X.T))) X.K ≤ g ^ (M + 1)

def MvPolynomialCondition_7 : Prop := ∀ (M r u v : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : Site M), IsClosedIsOpenCondition X B v →
  FormsNcardCondition X B u → X.ComputableNumberFieldCondition B (2 * (2 * M + 3) ^ ((M + 1) * u * v * 3 ^ X.n + 1)) 0 X.x

def MvPolynomialENNRealCondition : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (X : Site M),
  1 ≤ g * eNNReal_2 X B → IsClosedIsOpenCondition X B (2 * g * X.n.factorial)

variable (G : ℕ → ℕ)

def PolynomialMvPolynomialCondition_14 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : Site M),
  Data g B e ![] → X.CardNatAbsCondition g → (∃ j, aeval X.x (B j) ≠ 0) → ∃ c ≠ (0 : X.K), ∀ m i f, X.WittVectorMvPolynomialCondition B m i f →
    IsIntegralUpdateConditionCondition (X.x ∘ X.T) (G g * (m + i)) (c ^ (m + i) * f)

def MvPolynomialDataCondition_9 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : Site M),
  Data g B e ![] → X.CardNatAbsCondition g → (∃ j, aeval X.x (B j) ≠ 0) → FormsNcardCondition X B (G g)

def MvPolynomialDataCondition_21 : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : Site M),
  Data g B e ![] → X.CardNatAbsCondition g → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → IntermediateFieldIsAlgebraic_3 X B g → IsClosedIsOpenCondition X B (G g)

def MvPolynomialDataCondition_16 (Q : ∀ {M r : ℕ}, ℕ → Site M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ), Data g B e ![] →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), y 0 = 1 → (∃ j, aeval y (B j) ≠ 0) →
    (∀ X : Site M, 0 < X.n → Specialises X.x y → (∀ ρ, Bounded g ρ → aeval y ρ = 0 → aeval X.x ρ = 0) → Q g X B) →
    logHeight y ≤ G (g + finrank ℚ F) * (1 + count B e y + Real.log |(discr F : ℝ)|)

def CorollariesCondition_73 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_12 → NumberFieldPrimeCondition_19
def LiftAvoidsCentersCondition_4 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_12 → SubmoduleValuationSubringCondition_4 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → SubmoduleMvPolynomialCondition_7 G →
  AvoidsCenters G → PolynomialMvPolynomialCondition_14 G'
def LiftCondition_212 : Prop := NumberFieldPrimeCondition_19 → DegSubSummableDegData → ∀ G G', Lift G G' → PolynomialMvPolynomialCondition_14 G → MvPolynomialDataCondition_9 G'
def LiftCondition_230 : Prop := DepLamAllDepData → ∀ G G', Lift G G' → (MvPolynomialDataCondition_16 G fun g X B => IntermediateFieldIsAlgebraic_3 X B g) → MvPolynomialIsFormCondition_2 G'

end Arithmetic.Brody
