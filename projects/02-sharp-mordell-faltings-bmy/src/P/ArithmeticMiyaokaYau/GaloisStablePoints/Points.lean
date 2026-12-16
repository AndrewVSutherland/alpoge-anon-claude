import P.ArithmeticMiyaokaYau.FinitePlaceHeights.FinitePlaceInf

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] (v : k → ℝ) {s r : ℕ} (b : Fin s → k)

def ArithmeticCondition_199 : Prop := (∀ i, v (b i) = 1) ∧ ∀ i j, i ≠ j → v (b i - b j) = 1

def evalLeUniv (p : MvPolynomial (Fin s) ℤ) (i : Fin s) : k := aeval b (pderiv i p)

variable (u : Fin r → Fin s → k)

structure DepTauCardDepData (p : ℕ) : Prop where
  rank : ∃ (ρ : Fin r → k) (c : Fin s × Fin s → k), (∀ a, v (p * ρ a) ≤ 1) ∧ (∀ π, v (c π) ≤ 1) ∧
    ∀ a π, v (mvPolynomialInProof_3 b (u a) π - c π * ρ a) ≤ 1
  coord : ∀ a i, v (p * u a i) ≤ v (b i)
  unit : ∀ a i, v (b i) = 1 → v (p * u a i) < 1
  ratio : ∀ a i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
    v (p * (mvPolynomialInProof_3 b (u a) (i, j) - mvPolynomialInProof_3 b (u a) (i, l))) < 1

def CharZeroCondition (η : ℝ) : Prop := ∀ a, (∀ i, v (u a i / b i) ≤ Real.exp η) ∧ ∀ π, v (mvPolynomialInProof_3 b (u a) π) ≤ Real.exp η

end

section

variable (F : Type) [Field F] [Algebra F AlgebraicClosureCarrier] {s r : ℕ} (b : Fin s → AlgebraicClosureCarrier)

structure PointsImpl : Prop where
  inj : Function.Injective b
  ne : ∀ i, b i ≠ 0
  intermediateFieldAlgebraicNumbers : ∀ (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) i, ∃ j, γ (b i) = b j

structure ZModInfFinAbsoluteValueData (u : Fin r → Fin s → AlgebraicClosureCarrier) (η : ℝ) : Prop where
  zMod_5 : ∀ (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) i j, γ (b i) = b j → ∀ a, γ (u a i) = u a j
  inf : ∀ σ : AlgebraicClosureCarrier →+* ℂ, CharZeroCondition (fun a => ‖σ a‖) b u η
  fin : ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ, IsNonarchimedean v → ∀ p : ℕ, p.Prime → v p < 1 → DepTauCardDepData v b u p

end

def ArithmeticCondition : Prop := ∀ d s : ℕ, ∃ D : ℕ, NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → AlgebraicClosureCarrier, PointsImpl F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E AlgebraicClosureCarrier), finrank ℚ E ≤ D ∧ subalgebraInProof F ≤ subalgebraInProof E ∧
    (∀ i, subalgebraInProof E (b i)) ∧ ∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)
def ArithmeticConditionCondition_4 : Prop := NumberFieldPlaceCondition → ArithmeticCondition

def CardFilterCardCondition : Prop := ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  ∀ b : Fin n → AlgebraicClosureCarrier, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ evalLeUniv b q' ≠ 0
def ArithmeticCondition_48 : Prop := CardFilterCardCondition

def ArithmeticRelativeFormCarrier : Prop := ∀ (k : Type) [Field k] (s : ℕ),
  (∀ (n : ℕ) (g : Fin n → Fin s → k), LinearIndependent k g → ∃ (r : ℕ) (T : Fin r → Fin s), Function.Injective T ∧
    n + r = s ∧ ∀ y : Fin s → k, y ≠ 0 → (∀ i ∉ Set.range T, y i = 0) →
      LinearIndependent k (Fin.cons y g : Fin (n + 1) → Fin s → k)) ∧
  ∀ (r r' : ℕ) (u : Fin r' → Fin s → k) (T : Fin r → Fin s), (LinearIndependent k fun t a => u a (T t)) →
    ∃ σ : Fin r → Fin r', LinearIndependent k fun a => u (σ a)
def ArithmeticCondition_238 : Prop := ArithmeticRelativeFormCarrier

def AbsoluteValueMvPolynomialCondition : Prop := ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (s r : ℕ) (b : Fin s → AlgebraicClosureCarrier) (u : Fin r → Fin s → AlgebraicClosureCarrier),
  (∀ η, 0 ≤ η → CharZeroCondition v b u η → valuationEqOne_2 v b u r ≤ r * (r + η)) ∧
  (∀ η, 0 ≤ η → (∀ a π, v (mvPolynomialInProof_3 b (u a) π) ≤ Real.exp η) → valuationEqOne_2 v b u 1 ≤ η) ∧
  (IsNonarchimedean v → ∀ p : ℕ, p ≠ 0 → DepTauCardDepData v b u p →
    valuationEqOne_2 v b u r ≤ valuationEqOne_2 v b u 1 ∧ ∀ a π, v (p * mvPolynomialInProof_3 b (u a) π) ≤ 1)
def ArithmeticCondition_257 : Prop := AbsoluteValueMvPolynomialCondition

def AbsoluteValueFinitePlaceCondition : Prop := NumberFieldCondition_2 fun F _ _ _ => ∀ (P : FinitePlacePrimePrimeData F) (s r : ℕ) (b : Fin s → AlgebraicClosureCarrier)
  (u : Fin r → Fin s → AlgebraicClosureCarrier) (η : ℝ) (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (l : FinitePlace F), PointsImpl F b → ZModInfFinAbsoluteValueData F b u η →
    HermiteCondition v l → ArithmeticCondition_199 v b → ∀ a i, v (u a i) ≤ v (up (P.π l / P.p l))
def ArithmeticCondition_237 : Prop := NumberFieldPlaceCondition → AbsoluteValueFinitePlaceCondition

def FinrankPointsCondition : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → AlgebraicClosureCarrier,
  PointsImpl F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, dNotMemAdjoin l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, HermiteCondition v l → ArithmeticCondition_199 v b
def ArithmeticConditionCondition_25 : Prop := NumberFieldPlaceCondition → ArithmeticCondition → FinrankPointsCondition

def FinrankPointsCondition_2 : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → AlgebraicClosureCarrier) (r : ℕ) (u : Fin r → Fin s → AlgebraicClosureCarrier) (η : ℝ), 0 ≤ η → PointsImpl F b → ZModInfFinAbsoluteValueData F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + valuationLtOne_5 F + 1)
def ArithmeticCondition_313 : Prop := NumberFieldPlaceCondition → AbsoluteValueFinitePlaceCondition → FinrankPointsCondition → FinrankPointsCondition_2

structure CoordsPoleUnitAbsoluteValueData : Prop where
  split : ArithmeticCondition
  evalEqZero_6 : CardFilterCardCondition
  coords : ArithmeticRelativeFormCarrier
  pole : AbsoluteValueMvPolynomialCondition
  unit : AbsoluteValueFinitePlaceCondition
  supportLeLog : FinrankPointsCondition
  height : FinrankPointsCondition_2

end Arithmetic.Parshin.PluricanonicalDegree
