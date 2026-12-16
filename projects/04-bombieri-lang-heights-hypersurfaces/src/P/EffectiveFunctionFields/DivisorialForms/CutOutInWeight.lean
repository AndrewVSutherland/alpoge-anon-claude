import P.PointedCurveHeights.CurvesDiscsAndForms.AckCondition
import P.EffectiveVojtaInequality.SizeCalculusRules.IsDivisorial

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

structure LocMeasureCondition (d : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  y : Fin (d + 2) → K
  T : Fin n → Fin (d + 2)
  D : Basis (Fin n) K (Derivation ℚ K K)
  injective : Function.Injective y
  zero : y 0 = 0
  one : y 1 = 1
  top : gen y = ⊤
  basis : IsTranscendenceBasis ℚ (y ∘ T)
  dual : ArithmeticCondition_11 D (y ∘ T)

attribute [instance] LocMeasureCondition.field LocMeasureCondition.charZero

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def ValuationFilterCondition_3 (s : ℕ) (τ : Fin n → K) (O : ValuationSubring K) : Prop := ∃ z : Fin (n - 1) → K, ArithmeticCondition_2 O z ∧
  (∀ i, AlgOfSize s τ (z i)) ∧ ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def UpdateCondition_2 (τ : Fin n → K) (l : Fin n) (O : ValuationSubring K) : Prop := ArithmeticCondition_46 O (Function.update τ l (τ l)⁻¹) l

abbrev isUnitGtElim {N : ℕ} (e : Fin N → K) : Submodule ℚ K := Submodule.span ℚ (Set.range e)
end

namespace LocMeasureCondition
variable {d : ℕ} (X : LocMeasureCondition d)

abbrev τ : Fin X.n → X.K := X.y ∘ X.T
def FamImpl (s : ℕ) {N : ℕ} (e : Fin N → X.K) : Prop := N ≤ s ∧ ∀ i, AlgOfSize s X.τ (e i)
def ValuationCondition (O : ValuationSubring X.K) : Prop := ArithmeticCondition_2 O X.y ∧ ∀ a b, a ≠ b → O.valuation (X.y a - X.y b) = 1
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin X.n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (eNNReal_2 X.D u) ^ m
def ValuationSubringAlgebraMapCondition_2 (m : ℕ) (f : X.K) : Prop := ∀ O, IsDivisorialImpl X.n O → ∃ u, X.Le O m f u
def IsFormImpl (m : ℕ) (f : X.K) : Prop :=
  ∀ O, IsDivisorialImpl X.n O → ∃ u, (X.ValuationCondition O → ∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def ValuationENNRealCondition (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ 1 ≤ O.valuation (π ^ L * eNNReal_2 X.D u))
def CharZeroIsHomogeneousCondition (L m j : ℕ) (f : X.K) : Prop := (∀ a, X.ValuationSubringAlgebraMapCondition_2 m (X.y a ^ j * f)) ∧ ∀ O, X.ValuationCondition O → X.ValuationENNRealCondition O L m f
def MvPolynomialTotalDegreeCondition_7 (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, ValuationFilterCondition_3 s X.τ O ∧ AlgOfSize s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end LocMeasureCondition

def ValuationSubringMvPolynomial_7 : Prop := ∀ (d : ℕ) (X : LocMeasureCondition d) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin X.n) ℚ, Prime q → ArithmeticCondition_2 O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin X.n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      IsDivisorialImpl X.n O ∧ ∀ u, aeval X.τ q * eNNReal_2 X.D u ∈ O) ∧
  ∀ l, UpdateCondition_2 X.τ l O → IsDivisorialImpl X.n O ∧ ∀ u, eNNReal_2 X.D u ∈ O

def CharZeroValuationSubringCondition_32 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (u : Fin n → K)
  (D : Fin n → Derivation ℚ K K), AlgebraicIndependent ℚ u → ArithmeticCondition_11 D u → ArithmeticCondition_2 O u → (∀ j, ∀ x ∈ O, D j x ∈ O) →
    ∃ I : Fin (n - 1) → Fin n, ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval (u ∘ I) P) = 1

def ExpPrimesCondition : Prop := ∀ (d : ℕ) (X : LocMeasureCondition d) (O : ValuationSubring X.K) (π : X.K), IsDivisorialImpl X.n O → π ≠ 0 →
  O.valuation π < 1 → ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * eNNReal_2 X.D u) u₀

def PadicAlgClCondition : Prop := ∀ (d L m j : ℕ) (X : LocMeasureCondition d) (b : X.K) (Δ : MvPolynomial (Fin (d + 2)) ℤ), X.CharZeroIsHomogeneousCondition L m (j + 1) b →
  Δ.totalDegree ≤ L → aeval X.y Δ * b ∈ Algebra.adjoin ℚ (Set.range X.y) →
    ∀ a, X.IsFormImpl (m * L) (X.y a ^ (j * L) * (b ^ L * aeval X.y Δ))

variable (G : ℕ → ℕ)

def FamMvPolynomialCondition : Prop := ∀ (g d : ℕ) (X : LocMeasureCondition d), X.FamImpl g X.y → ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  Bounded (G g) H ∧ ∀ O : ValuationSubring X.K, ArithmeticCondition_2 O X.τ → O.valuation (aeval X.τ H) = 1 →
    X.ValuationCondition O ∧ ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O

def AlgebraicNumbersGenusCondition : Prop := ∀ (g d : ℕ) (X : LocMeasureCondition d), X.FamImpl g X.y → ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  Bounded (G g) H ∧ ∀ m f, X.IsFormImpl m f → IsIntegral (ring X.τ) (aeval X.τ H ^ m * f)

def FamIsIntegralCondition : Prop := ∀ (g d : ℕ) (X : LocMeasureCondition d), X.FamImpl g X.y → ∃ (N : ℕ) (e : Fin N → X.K), X.FamImpl (G g) e ∧
  ∀ x, IsIntegral (ring X.τ) x → (∀ l O, UpdateCondition_2 X.τ l O → x / X.τ l ^ g ∈ O) → x ∈ isUnitGtElim e

def FamIsFormCondition : Prop := ∀ (g d m : ℕ) (X : LocMeasureCondition d), X.FamImpl g X.y → m ≤ g → ∃ (N : ℕ) (e : Fin N → X.K),
  X.FamImpl (G g) e ∧ ∀ f, X.IsFormImpl m f → f ∈ isUnitGtElim e

def FamValuationSubringCondition_2 : Prop := ∀ (s d m N : ℕ) (X : LocMeasureCondition d) (e : Fin N → X.K), X.FamImpl s X.y → X.FamImpl s e → m ≤ s →
  ∀ f ∈ isUnitGtElim e, X.ValuationSubringAlgebraMapCondition_2 m f → ∀ O : ValuationSubring X.K, (∀ q : ℚ, (q : X.K) ∈ O) → ∃ u, X.FamImpl (G s) u ∧ X.Le O m f u

def ValuationSubringFamCondition : Prop := ∀ (s d N : ℕ) (X : LocMeasureCondition d) (w : Fin N → X.K) (φ : X.K) (O : ValuationSubring X.K),
  X.FamImpl s X.y → X.FamImpl s w → (∀ i, X.τ i ∈ gen w) → ArithmeticCondition_2 O w → φ ∉ O → ∃ O', ValuationFilterCondition_3 (G s) X.τ O' ∧ ArithmeticCondition_2 O' w ∧ φ ∉ O'

def CutOutInWeightImpl : Prop := ∀ (s d N : ℕ) (X : LocMeasureCondition d) (φ : Fin N → X.K) (O : ValuationSubring X.K), X.FamImpl s X.y → X.FamImpl s φ →
  ValuationFilterCondition_3 s X.τ O → (∃ l, φ l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
    ∀ c : Fin N → ℚ, ∑ i, c i • φ i ∈ O → ∑ i, c i * a i = 0

def FamCondition_8 : Prop := ∀ (s d m N : ℕ) (X : LocMeasureCondition d) (e : Fin N → X.K) (b : X.K), X.FamImpl s X.y → X.FamImpl s e → m ≤ s →
  ¬ X.ValuationSubringAlgebraMapCondition_2 m b → X.MvPolynomialTotalDegreeCondition_7 (G s) b {f | f ∈ isUnitGtElim e ∧ X.ValuationSubringAlgebraMapCondition_2 m f}

def EqvMvPolynomialCondition : Prop := ∀ (s d m : ℕ) (X : LocMeasureCondition d) (b : X.K) (O : ValuationSubring X.K) (u : Fin X.n → X.K), X.FamImpl s X.y →
  m ≤ s → AlgOfSize s X.τ b → X.ValuationCondition O → X.FamImpl s u → (∀ i, O.valuation (u i) = 1) → eNNReal_2 X.D u ≠ 0 →
  X.Le O m b u ∨ (∃ u', X.FamImpl (G s) u' ∧ (∀ i, O.valuation (u' i) = 1) ∧
    O.valuation (eNNReal_2 X.D u) < O.valuation (eNNReal_2 X.D u')) ∨ X.MvPolynomialTotalDegreeCondition_7 (G s) b {f | X.IsFormImpl m f}

def ValuationSubringFamCondition_2 : Prop := ∀ (s d L m : ℕ) (X : LocMeasureCondition d) (b : X.K) (O : ValuationSubring X.K), X.FamImpl s X.y → 0 < L →
  L ≤ s → m ≤ s → AlgOfSize s X.τ b → X.ValuationCondition O → X.ValuationENNRealCondition O L m b ∨ X.MvPolynomialTotalDegreeCondition_7 (G s) b {f | X.IsFormImpl m f}

def MatrixTranslateIsSymmPhaseCases : Prop := ∀ (s d L m j N : ℕ) (X : LocMeasureCondition d) (e : Fin (N + 1) → X.K), X.FamImpl s X.y → X.FamImpl s e → 0 < L →
  L + m + j ≤ s → (∃ l, ¬ X.CharZeroIsHomogeneousCondition L m j (e l)) → ∃ e' : Fin N → X.K, X.FamImpl (G s) e' ∧ (∀ i, e' i ∈ isUnitGtElim e) ∧
    ∀ f ∈ isUnitGtElim e, (∀ a, X.IsFormImpl m (X.y a ^ j * f)) → f ∈ isUnitGtElim e'

def ConeConeCondition : Prop := ∀ (s d L m j N : ℕ) (X : LocMeasureCondition d) (e : Fin N → X.K), X.FamImpl s X.y → X.FamImpl s e → 0 < L →
  L + m + j ≤ s → ∀ f ∈ isUnitGtElim e, f ≠ 0 → (∀ a, X.IsFormImpl m (X.y a ^ j * f)) →
    ∃ b ∈ isUnitGtElim e, b ≠ 0 ∧ AlgOfSize (G s) X.τ b ∧ X.CharZeroIsHomogeneousCondition L m j b

def FamAlgOfSizeCondition_3 : Prop := ∀ (g d : ℕ) (X : LocMeasureCondition d), X.FamImpl g X.y → ∃ (m j : ℕ) (f : X.K), 0 < m ∧ m + j ≤ G g ∧
  g * m ≤ (g + 1) * j ∧ f ≠ 0 ∧ AlgOfSize (G g) X.τ f ∧ ∀ a, X.IsFormImpl m (X.y a ^ j * f)

def LiftCondition_146 : Prop := CharZeroValuationSubringCondition_12 → CharZeroValuationSubringCondition_10 → EtaleCoordinatesAlgOfSizeCondition → ValuationSubringMvPolynomial_7
def LiftCondition_191 : Prop := CharZeroValuationSubringCondition_8 → CharZeroValuationSubringCondition_32
def LiftCondition_201 : Prop := CharZeroValuationSubringCondition_10 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → ExpPrimesCondition
def LiftCondition_183 : Prop := ExpPrimesCondition → PadicAlgClCondition
def LiftCondition_204 : Prop := IntermediateFieldAdjoinCondition_5 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → IsHomogeneousGenCondition_2 G → FamMvPolynomialCondition G'
def ArithmeticVariantsCondition_8 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_12 → ValuationSubringMvPolynomial_7 → ∀ G, FamMvPolynomialCondition G → AlgebraicNumbersGenusCondition G
def LiftCondition_175 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_12 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → IsHomogeneousGenCondition_2 G → FamIsIntegralCondition G'
def LiftCutOutInWeightCondition_3 : Prop := ValuationSubringMvPolynomial_7 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → AlgebraicNumbersGenusCondition G → FamIsIntegralCondition G → FamIsFormCondition G'
def LiftCutOutInWeightCondition_2 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_12 → ∀ G, SizeCalculus.FamAlgebraicIndependentCondition G → ValuationSubringFamCondition G
def CutOutInWeightFinrankCondition : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CutOutInWeightImpl G'
def LiftFamConditionCondition : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → FamValuationSubringCondition_2 G → ValuationSubringFamCondition G → FamCondition_8 G'
def LiftLiftConditionCondition_2 : Prop := EtaleCoordinatesAlgOfSizeCondition → CharZeroValuationSubringCondition_32 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → AppSubMatrixDistribSMulData G → DerivationIntermediateFieldCondition G → EqvMvPolynomialCondition G'
def LiftConditionLiftCondition_3 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → EqvMvPolynomialCondition G → ValuationSubringFamCondition_2 G'
def LiftCondition : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CutOutInWeightImpl G → FamCondition_8 G → ValuationSubringFamCondition_2 G → MatrixTranslateIsSymmPhaseCases G'
def ModelConditionCondition_13 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → MatrixTranslateIsSymmPhaseCases G → ConeConeCondition G'
def LiftCondition_151 : Prop := BasisDerivationCondition → PadicAlgClCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → FamIsFormCondition G → ConeConeCondition G → FamAlgOfSizeCondition_3 G'

end Arithmetic.MilnorWood.TupleHeightInequality
