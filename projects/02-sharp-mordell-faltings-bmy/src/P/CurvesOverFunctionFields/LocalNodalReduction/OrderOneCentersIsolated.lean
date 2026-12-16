import P.ArithmeticMiyaokaYau.NodalCharts.Local

noncomputable section

namespace Arithmetic.Parshin.Val

open Module FunctionFieldCurves IntermediateField Polynomial
open scoped NNReal Classical

abbrev logHeightLeFinrank_2 {k : Type} [Field k] (β : Valuation k ℝ≥0) : k → ℝ := fun a => β a

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def ValuationAlgebraMapNatTraceDualData (β : Valuation k ℝ≥0) (x : K) (c : k) (ρ : ℝ) (w : Valuation K ℝ≥0) : Prop :=
  ∀ p, (w (aeval x p) : ℝ) = algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ

def AevalAdjoinSimpleCondition (X : Frame k K) (φ : K) : Prop := aeval (AdjoinSimple.gen k X.x) (algebraicIndependentEqZero X φ) = Algebra.trace k⟮X.x⟯ K φ

def submoduleInProof_2 (X : Frame k K) (c : k) (η : K) : k := ∑ᶠ (y : PlaceImpl k K) (_ : y.oneLeFinrank 1 (X.x - algebraMap k K c)), X.finrankBound y η

def mvPolynomialEqEval {s : ℕ} (b r : Fin s → k) : k[X] := ∑ i, C (r i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j))

structure ValuationCoeffTaylorData (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ) : Prop where
  coeff : ∀ p j, β ((taylor c p).coeff j) * ρ ^ j ≤ algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ
  hitImpl : ∀ p, ∃ j, algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ = β ((taylor c p).coeff j) * ρ ^ j
  zero : ∀ p, algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ = 0 ↔ p = 0
  add : ∀ p q, algebraicIndependentIdentity (logHeightLeFinrank_2 β) (p + q) c ρ ≤ max (algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ) (algebraicIndependentIdentity (logHeightLeFinrank_2 β) q c ρ)
  mul : ∀ p q, algebraicIndependentIdentity (logHeightLeFinrank_2 β) (p * q) c ρ = algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ * algebraicIndependentIdentity (logHeightLeFinrank_2 β) q c ρ
  const : ∀ a, algebraicIndependentIdentity (logHeightLeFinrank_2 β) (C a) c ρ = β a
  lin : ∀ a, algebraicIndependentIdentity (logHeightLeFinrank_2 β) (Polynomial.X - C a) c ρ = max ρ (β (c - a))
  aevalEqPolynomial : ∀ p, algebraicIndependentIdentity (logHeightLeFinrank_2 β) (derivative p) c ρ * ρ ≤ algebraicIndependentIdentity (logHeightLeFinrank_2 β) p c ρ

def FrameCondition_7 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ), (Fin s → k) → Prop) :
    Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (X : Frame k K) (s : ℕ) (b : Fin s → k),
  AnalyticOnNhdSubfieldCondition X b → p k K X s b

def AbsoluteValueValuationCondition : Prop := ∀ (k : Type) [Field k] (v : AbsoluteValue k ℝ), (∀ n : ℕ, v n ≤ 1) →
  ∃ β : Valuation k ℝ≥0, ⇑v = logHeightLeFinrank_2 β

def ValuationCondition_7 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (c : k) (ρ : ℝ), 0 < ρ → ValuationCoeffTaylorData β c ρ

def ValuationTranscendentalCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (x : K) (c : k),
  (∀ ρ > 0, Transcendental k x → Algebra.IsAlgebraic k⟮x⟯ K → ∃ w, ValuationAlgebraMapNatTraceDualData β x c ρ w) ∧
  (IsAlgClosed k → ∀ e ≠ 0, ∀ w, ValuationAlgebraMapNatTraceDualData β x c (β e) w ↔ ContinuousOnPtsCondition β w ((x - algebraMap k K c) / algebraMap k K e))

def FiniteDimensionalCharZeroCondition_3 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  (w₀ : Valuation K ℝ≥0) (φ : K), ∃ w : Valuation K ℝ≥0, (∀ a, w (algebraMap k K a) = w₀ (algebraMap k K a)) ∧
    ∀ i : ℕ, w₀ (algebraMap k K (Algebra.trace k K (φ ^ i))) ≤ w φ ^ i

def FiniteDimensionalCharZeroCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k] (φ : K),
  ∃ e : ℕ → k, e 0 = 1 ∧ (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * Algebra.trace k K (φ ^ (j - i))) ∧
    ∑ j ∈ Finset.range (finrank k K + 1), e j • φ ^ (finrank k K - j) = 0

def FiniteDimensionalCharZeroCondition_2 : Prop := ∀ (k K Γ : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [CharZero k]
  [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) (φ : K) (γ : Γ) (N : ℕ), finrank k K ≤ N → w (N.factorial : K) = 1 →
    (∀ i < finrank k K, w (algebraMap k K (Algebra.trace k K (φ ^ (i + 1)))) ≤ γ ^ (i + 1)) → w φ ≤ γ

def FramePlaceCondition_10 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (X : Frame k K) (φ : K),
  (∀ y : PlaceImpl k K, y.oneLeFinrank 0 X.x → y.oneLeFinrank 0 φ) → AevalAdjoinSimpleCondition X φ ∧
    ∀ m : ℕ, (∀ y : PlaceImpl k K, ¬y.oneLeFinrank 0 X.x → y.oneLeFinrank (m * y.valuationIdentity X.x) φ) → (algebraicIndependentEqZero X φ).natDegree ≤ m

def FrameConditionPlaceCondition_2 : Prop := FrameCondition_7 fun k K _ _ _ X _ b => ∀ φ, (∀ y : PlaceImpl k K, y.oneLeFinrank 0 X.x → y.oneLeFinrank 0 φ) →
  ∀ c ∉ Set.range b, (algebraicIndependentEqZero X φ).eval c = ∑ᶠ (y : PlaceImpl k K) (_ : y.oneLeFinrank 1 (X.x - algebraMap k K c)), y.val φ

def FiniteDimensionalSubalgebraCondition : Prop := FrameCondition_7 fun k K _ _ _ X _ b => Transcendental k X.x ∧ FiniteDimensional k⟮X.x⟯ K ∧ 0 < asIdealEqP X ∧
  (∀ c, {y : PlaceImpl k K | y.oneLeFinrank 1 (X.x - algebraMap k K c)}.Finite) ∧ ∀ y : PlaceImpl k K,
    (¬y.oneLeFinrank 0 X.x → X.K y = -2 ∧ ∀ c, y.valuationIdentity (X.x - algebraMap k K c) = -1) ∧
    ∀ c, y.oneLeFinrank 1 (X.x - algebraMap k K c) → y.oneLeFinrank 0 X.x ∧ y.val X.x = c ∧ X.K y = y.valuationIdentity (X.x - algebraMap k K c) - 1 ∧
      (c ∉ Set.range b → X.K y = 0) ∧ ∀ c' ≠ c, y.valuationIdentity (X.x - algebraMap k K c') = 0

def FrameConditionNatDegreeCondition : Prop := FrameCondition_7 fun _ _ _ _ _ X s b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ i : ℕ,
  AevalAdjoinSimpleCondition X ((φ * endInProof_2 X b ^ w) ^ i) ∧ (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ i)).natDegree ≤ (s - 2) * w * i

def FrameConditionSubmoduleCondition : Prop := FrameCondition_7 fun k K _ _ _ X _ b => ∀ η ∈ X.R 2 0, ∑ i, submoduleInProof_2 X (b i) η = 0 ∧ ∀ c ∉ Set.range b,
  ∑ᶠ (y : PlaceImpl k K) (_ : y.oneLeFinrank 1 (X.x - algebraMap k K c)), y.val η = ∑ i, submoduleInProof_2 X (b i) η / (c - b i)

def PrimeCharPCondition_10 : Prop := FrameCondition_7 fun _ _ _ _ _ X _ b => ∀ η ∈ X.R 2 0, AevalAdjoinSimpleCondition X (η * endInProof_2 X b) ∧
  algebraicIndependentEqZero X (η * endInProof_2 X b) = mvPolynomialEqEval b (fun i => submoduleInProof_2 X (b i) η) ∧
  algebraicIndependentEqZero X (η * endInProof_2 X b ^ 2) = mvPolynomialEqEval b (fun i => submoduleInProof_2 X (b i) η) * ∏ j, (Polynomial.X - C (b j)) ∧
  ∀ u, evalEqZero X b u η = ∑ i, u i * submoduleInProof_2 X (b i) η

def FrameConditionDerivationCondition : Prop := FrameCondition_7 fun k K _ _ _ X _ b => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ K K), RedAlgebraMapMapAlgebraMapOnFunData d a →
  a X.x = 0 → ∀ η ∈ X.R 2 0, flipCondition X a η = -∑ i, d (b i) * submoduleInProof_2 X (b i) η

def ConstantHAbcStatementCondition : Prop := FrameCondition_7 fun k _ _ _ _ X _ b => ∀ v : k → ℝ, (∀ a, 0 ≤ v a) → v 0 = 0 →
  (∀ a a', v (a * a') = v a * v a') → ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ a : k,
    (∀ c ρ, 0 ≤ ρ → 0 ≤ valuationLtIsAlgebraic v X b w φ c ρ ∧ valuationLtIsAlgebraic v X b w (a • φ) c ρ = v a * valuationLtIsAlgebraic v X b w φ c ρ) ∧
      0 ≤ matrixInProof_26 v X b w φ ∧ matrixInProof_26 v X b w (a • φ) = v a * matrixInProof_26 v X b w φ

def FrameConditionValuationCondition_9 : Prop := FrameCondition_7 fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (w : ℕ), ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0,
  ∃ ν, ValuationAlgebraMapNatTraceDualData β X.x c ρ ν ∧ valuationLtIsAlgebraic (logHeightLeFinrank_2 β) X b w φ c ρ ≤ ν φ * ρ ^ w

def BelowInProof : Prop := FrameCondition_7 fun k _ _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), asIdealEqP X ≤ N → β (N.factorial : k) = 1 →
  ∀ φ ∈ X.R w 0, ∀ c, ∀ ρ > 0, ∀ ν, ValuationAlgebraMapNatTraceDualData β X.x c ρ ν → ν φ * ρ ^ w ≤ valuationLtIsAlgebraic (logHeightLeFinrank_2 β) X b w φ c ρ

def ValuationValuationSubringCondition_2 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0) (V : ValuationSubring K)
  (x : K) (s m : ℕ) (b : Fin s → k) (i : Fin s) (p : k[X]), (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) →
  Function.Injective b → 2 ≤ s → (∀ c, x ≠ algebraMap k K c) → p.natDegree ≤ (s - 1) * m →
  (∀ j, V.valuation (x - algebraMap k K (b i)) ≤ V.valuation (x - algebraMap k K (b j))) →
  (∀ j ≠ i, algebraicIndependentIdentity (logHeightLeFinrank_2 β) p (b i) (β (b i - b j)) ≤
    (∏ l ∈ Finset.univ.erase i, max (β (b i - b j)) (β (b i - b l)) : ℝ≥0) ^ m) →
      aeval x p / (∏ l ∈ Finset.univ.erase i, (x - algebraMap k K (b l))) ^ m ∈ V

def FrameConditionValuationCondition_4 : Prop := FrameCondition_7 fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ) (V : ValuationSubring K),
  asIdealEqP X ≤ N → β (N.factorial : k) = 1 → (∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) → ∀ φ ∈ X.R w 0, matrixInProof_26 (logHeightLeFinrank_2 β) X b w φ ≤ 1 →
    ∃ i, φ * (X.x - algebraMap k K (b i)) ^ w ∈ V

def IsAlgClosedCharZeroCondition_13 : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (f : E[X]) (N : ℕ)
  (α α' : E), f ≠ 0 → f.natDegree ≤ N → f.IsRoot α → f.IsRoot α' → α ≠ α' →
    ∃ a, (derivative f).IsRoot a ∧ w (N.factorial : E) * w (α - a) ≤ w (α - α')

def OrderOneCentersIsolated : Prop := ∀ (E : Type) [Field E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E) (α : E) (R : Multiset E)
  (κ γ : ℝ≥0), (∀ a ∈ R, κ * max (w α) (w a) ≤ w (α - a)) → α ≠ 0 →
  (∀ j, γ * w (D (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) ≤
    w (((α ::ₘ R).map fun a => Polynomial.X - C a).prod.coeff j)) → γ * κ ^ R.card * w (D α) ≤ w α

def IsAlgClosedCharZeroCondition_22 : Prop := ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E] (w : Valuation E ℝ≥0) (D : Derivation ℤ E E)
  (k : Subfield E) (γ : ℝ≥0) (N : ℕ), (∀ a ∈ k, γ * w (D a) ≤ w a) → ∀ α : E, IsIntegral k α →
    (minpoly k α).natDegree ≤ N → γ * w (N.factorial : E) ^ N ^ 2 * w (D α) ≤ w α

def lamInProof : Prop := FrameCondition_7 fun k _ _ _ _ X _ _ => ∀ (β : Valuation k ℝ≥0) (N : ℕ), asIdealEqP X ≤ N → ∀ c, ∀ ρ > 0, ∀ ν,
  ValuationAlgebraMapNatTraceDualData β X.x c ρ ν → ∀ u, (β (N.factorial : k) : ℝ) ^ N ^ 2 * ν (X.D u) * ρ ≤ ν u

def ValuationMaxCondition : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r : Fin s → k) (c : k), ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, r i) * ∏ j, max ρ (β (c - b j)) ≤ ρ * algebraicIndependentIdentity (logHeightLeFinrank_2 β) (mvPolynomialEqEval b r) c ρ

def FrameConditionValuationCondition_3 : Prop := FrameCondition_7 fun k _ _ _ _ X _ b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ c, ∀ ρ > (0 : ℝ),
  β (∑ i with β (b i - c) < ρ, submoduleInProof_2 X (b i) η) * ρ ≤ valuationLtIsAlgebraic (logHeightLeFinrank_2 β) X b 2 η c ρ ∧
    β (∑ i with β (b i - c) < ρ, submoduleInProof_2 X (b i) η * (b i - c)) ≤ valuationLtIsAlgebraic (logHeightLeFinrank_2 β) X b 2 η c ρ

def ValuationInjectiveCondition : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b : Fin s → k), Function.Injective b →
  ∃ p : Fin s → Fin s, (∀ u r : Fin s → k, ∑ i, r i = 0 →
    ∑ i, u i * r i = ∑ i, (u i - u (p i)) * ∑ l with β (b l - b i) < β (b i - b (p i)), r l) ∧
  ∀ i, p i ≠ i → ∀ l, β (b l - b (p i)) = β (b i - b (p i)) →
    ∃ j, p j = p i ∧ β (b j - b (p i)) = β (b i - b (p i)) ∧ β (b l - b j) < β (b i - b (p i)) ∧
      ∀ j', p j' = p i → β (b l - b j') < β (b i - b (p i)) → j' = j

def MvPolynomialWittVectorDegJacData : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s : ℕ) (b r u : Fin s → k), Function.Injective b →
  ∑ i, r i = 0 → (∀ i j, β (∑ l with β (b l - b i) < β (b i - b j), r l) * β (b i - b j) ≤ 1) →
  (∀ i (ρ : ℝ), β (∑ l with β (b l - b i) < ρ, r l * (b l - b i)) < 1) → (∀ π, β (mvPolynomialInProof_3 b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (mvPolynomialInProof_3 b u (i, j) - mvPolynomialInProof_3 b u (i, l)) < 1) → β (∑ i, u i * r i) < 1

def FrameConditionValuationCondition_5 : Prop := FrameCondition_7 fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0,
  ∃ Λ : Fin s × Fin s → k, (∀ π, β (Λ π) ≤ matrixInProof_26 (logHeightLeFinrank_2 β) X b 2 η) ∧ ∀ u, evalEqZero X b u η = ∑ π, mvPolynomialInProof_3 b u π * Λ π

def FrameConditionValuationCondition_7 : Prop := FrameCondition_7 fun k _ _ _ _ X s b => ∀ β : Valuation k ℝ≥0, ∀ η ∈ X.R 2 0, ∀ u : Fin s → k,
  (∀ i, {ρ | 0 < ρ ∧ 1 ≤ valuationLtIsAlgebraic (logHeightLeFinrank_2 β) X b 2 η (b i) ρ}.Finite) → (∀ π, β (mvPolynomialInProof_3 b u π) ≤ 1) →
  (∀ i j l, β (b i - b j) = β (b i - b l) → β (mvPolynomialInProof_3 b u (i, j) - mvPolynomialInProof_3 b u (i, l)) < 1) → β (evalEqZero X b u η) < 1

def MatrixMvPolynomialCondition_23 : Prop := ∀ (k : Type) [Field k] (v : k → ℝ) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k) (n : ℕ),
  (∀ a, 0 ≤ v a) → v 1 = 1 → 0 ≤ valuationEqOne_2 v b u n ∧ ∀ y : ℝ, valuationEqOne_2 v b u n ≤ y ↔ ∀ q ≤ n,
    ∀ (σ : Fin q → Fin r) (τ : Fin q → Fin s × Fin s), v (Matrix.of fun i j => mvPolynomialInProof_3 b (u (σ i)) (τ j)).det ≤ Real.exp y

def ValuationMvPolynomialCondition_5 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (c : Fin s × Fin s → k) (ρ : Fin r → k), (∀ a π, β (mvPolynomialInProof_3 b (u a) π - c π * ρ a) ≤ 1) →
    ∀ n, valuationEqOne_2 (logHeightLeFinrank_2 β) b u n ≤ valuationEqOne_2 (logHeightLeFinrank_2 β) b u 1

def ValuationConditionProCondition : Prop := AbsoluteValueValuationCondition
def ValuationConditionCondition_5 : Prop := ValuationCondition_7
def ValuationConditionProCondition_2 : Prop := NodalReduction.IsAlgebraicValuationCondition_2 → ValuationCondition_7 → ValuationTranscendentalCondition
def ArithmeticValCondition_4 : Prop := NodalReduction.IsAlgebraicValuationCondition_2 → FiniteDimensionalCharZeroCondition_3
def ArithmeticConditionCondition_21 : Prop := FiniteDimensionalCharZeroCondition
def ArithmeticConditionCondition_65 : Prop := FiniteDimensionalCharZeroCondition → FiniteDimensionalCharZeroCondition_2
def ArithmeticConditionCondition_44 : Prop := CardInjectiveSupportMonomialPrimes → FramePlaceCondition_10
def CardConditionSchemeSettingCondition : Prop := CardInjectiveSupportMonomialPrimes → NodalReduction.FramePlaceCondition → FiniteDimensionalSubalgebraCondition
def ArithmeticConditionCondition_37 : Prop := CardInjectiveSupportMonomialPrimes → FiniteDimensionalSubalgebraCondition → FramePlaceCondition_10 → FrameConditionPlaceCondition_2
def ArithmeticConditionCondition_32 : Prop := CardInjectiveSupportMonomialPrimes → FiniteDimensionalSubalgebraCondition → FramePlaceCondition_10 → FrameConditionNatDegreeCondition
def ValuationConditionCondition_22 : Prop := CardInjectiveSupportMonomialPrimes → FiniteDimensionalSubalgebraCondition → FrameConditionSubmoduleCondition
def ArithmeticCondition_121 : Prop := CardInjectiveSupportMonomialPrimes → FiniteDimensionalSubalgebraCondition → FramePlaceCondition_10 → FrameConditionPlaceCondition_2 → FrameConditionSubmoduleCondition → PrimeCharPCondition_10
def ValuationConditionBelowCondition : Prop := CardInjectiveSupportMonomialPrimes → FiniteDimensionalSubalgebraCondition → FrameConditionDerivationCondition
def ValuationConditionBelowCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → FrameDerivationCondition → FiniteDimensionalSubalgebraCondition → PrimeCharPCondition_10 → FrameConditionDerivationCondition → FrameDerivationCondition_3
def CardConditionCondition_2 : Prop := FiniteDimensionalSubalgebraCondition → FrameConditionNatDegreeCondition → ConstantHAbcStatementCondition
def ValuationConditionBelowCondition_4 : Prop := ValuationCondition_7 → ValuationTranscendentalCondition → FiniteDimensionalCharZeroCondition_3 → FiniteDimensionalSubalgebraCondition → FrameConditionNatDegreeCondition → FrameConditionValuationCondition_9
def ValuationConditionBelowCondition_3 : Prop := ValuationCondition_7 → FiniteDimensionalCharZeroCondition_2 → FiniteDimensionalSubalgebraCondition → FrameConditionNatDegreeCondition → BelowInProof
def ValuationConditionOrderOneCenters_2 : Prop := ValuationCondition_7 → ValuationValuationSubringCondition_2
def ValuationConditionOrderOneCenters : Prop := ValuationCondition_7 → FiniteDimensionalCharZeroCondition_2 → FiniteDimensionalSubalgebraCondition → FrameConditionNatDegreeCondition → ValuationValuationSubringCondition_2 → FrameConditionValuationCondition_4
def ValuationConditionOrderOneCenters_3 : Prop := ValuationCondition_7 → IsAlgClosedCharZeroCondition_13
def OrderOneCentersIsolatedCondition : Prop := ValuationCondition_7 → OrderOneCentersIsolated
def OrderOneCentersIsolatedValuation : Prop := IsAlgClosedCharZeroCondition_13 → OrderOneCentersIsolated → IsAlgClosedCharZeroCondition_22
def NumberFieldMvPolynomialCondition_11 : Prop := CardInjectiveSupportMonomialPrimes → NodalReduction.IsAlgebraicValuationCondition_2 → ValuationCondition_7 → FiniteDimensionalSubalgebraCondition → IsAlgClosedCharZeroCondition_22 → lamInProof
def ValuationConditionCondition_12 : Prop := ValuationCondition_7 → ValuationMaxCondition
def ValuationConditionCondition_36 : Prop := ValuationCondition_7 → FiniteDimensionalSubalgebraCondition → FrameConditionSubmoduleCondition → PrimeCharPCondition_10 → ValuationMaxCondition → FrameConditionValuationCondition_3
def ArithmeticValCondition_2 : Prop := ValuationInjectiveCondition
def ArithmeticValCondition : Prop := ValuationInjectiveCondition → MvPolynomialWittVectorDegJacData
def ArithmeticValCondition_5 : Prop := FrameConditionSubmoduleCondition → PrimeCharPCondition_10 → ConstantHAbcStatementCondition → FrameConditionValuationCondition_3 → ValuationInjectiveCondition → FrameConditionValuationCondition_5
def ArithmeticValCondition_3 : Prop := FrameConditionSubmoduleCondition → PrimeCharPCondition_10 → FrameConditionValuationCondition_3 → MvPolynomialWittVectorDegJacData → FrameConditionValuationCondition_7
def ArithmeticValCondition_6 : Prop := MatrixMvPolynomialCondition_23
def ArithmeticValCondition_7 : Prop := MatrixMvPolynomialCondition_23 → ValuationMvPolynomialCondition_5

structure ModelCondition : Prop where
  valuationInProof_4 : AbsoluteValueValuationCondition
  poly : ValuationCondition_7
  metricStrictBound : ValuationTranscendentalCondition
  polynomialIdentity_7 : FiniteDimensionalCharZeroCondition
  valuationInProof_39 : FiniteDimensionalCharZeroCondition_3
  orderOfCard : FiniteDimensionalCharZeroCondition_2
  rangeNatDegree_6 : FramePlaceCondition_10
  valuationInProof_7 : FrameConditionPlaceCondition_2
  cardIffValuationIdentity : FiniteDimensionalSubalgebraCondition
  mvPolynomialInProof_55 : FrameConditionNatDegreeCondition
  valuationInProof_15 : FrameConditionSubmoduleCondition
  traceForm : PrimeCharPCondition_10
  valuationInProof_13 : FrameDerivationCondition_3
  evalDistinct_2 : ConstantHAbcStatementCondition
  valuationInProof_12 : FrameConditionValuationCondition_9
  below : BelowInProof
  valuationInProof_16 : FrameConditionValuationCondition_4
  powDvdIdeal : lamInProof
  onePointZMod_25 : FrameConditionValuationCondition_5
  valuationInProof_18 : FrameConditionValuationCondition_7
  pole : MatrixMvPolynomialCondition_23
  valuationInProof_32 : ValuationMvPolynomialCondition_5

end Arithmetic.Parshin.Val
