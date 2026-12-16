import P.ArithmeticMiyaokaYau.GaloisStablePoints.Points
import P.CurvesOverFunctionFields.LocalNodalReduction.OrderOneCentersIsolated

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

def NumberFieldCondition_6 (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] (n : ℕ),
    ComputableIrreducibleCondition F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K]
  [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (n : ℕ) (C : ComputableIrreducibleCondition F K n), p F K n C

def FrameCondition_8 (p : ∀ (K : Type) [Field K] [Algebra AlgebraicClosureCarrier K] (_ : Frame AlgebraicClosureCarrier K) (s : ℕ), (Fin s → AlgebraicClosureCarrier) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier),
    AnalyticOnNhdSubfieldCondition X b → p K X s b

section

variable {F K : Type} [Field F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] {n : ℕ} (C : ComputableIrreducibleCondition F K n)
  (β : Valuation AlgebraicClosureCarrier ℝ≥0) (X : Frame AlgebraicClosureCarrier K) {s : ℕ} (b : Fin s → AlgebraicClosureCarrier) (W : Finset ℕ) {g : ℕ}
  (G : ∀ w, Fin (dim g w) → K)

structure BranchPointsPointsDimData (N : ℕ) : Prop where
  branch : AnalyticOnNhdSubfieldCondition X b
  points : PointsImpl F b
  rat : C.RationalPointInProof F X.x
  le : asIdealEqP X + s ≤ N

def SubmoduleCondition : Prop := ∀ w ∈ W, ∀ j c, ∀ ρ > 0, ∀ μ, ValuationAlgebraMapNatTraceDualData β X.x c ρ μ → μ (G w j) * ρ ^ w ≤ 1

def ValFrameCondition (ν : ℕ) : Prop := ∀ i, ∃ Z : Finset ℝ, ∀ ρ > 0, ρ ∉ Z → ∀ μ, ValuationAlgebraMapNatTraceDualData β X.x (b i) ρ μ →
  (∀ w ∈ W, ∀ j j', μ (G w j * X.D (G w j') - G w j' * X.D (G w j)) * ρ ^ (2 * w + 1) < 1) ∧
    ∀ j : Fin (dim g 2), ν ≤ j → μ (G 2 j) * ρ ^ 2 < 1

structure ValuationCondition (ν : ℕ) : Prop where
  isOpenMemTarget : ∀ w ∈ W, CondSuccCondition (logHeightLeFinrank_2 β) X b w (G w) 0
  low : SubmoduleCondition β X W G
  thin : ValFrameCondition β X b W G ν

abbrev valuationStrictBound (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (w : ℕ) (i : Fin (dim g w)) : K :=
  ∑ j, up (c w i j) • G w j

variable (F) in
def valuationPrimes [NumberField F] (N : ℕ) (B : ℝ) : Prop := ∃ κ : FinitePlace F → ℝ, 0 ≤ κ ∧
  (∀ S : Finset (FinitePlace F), ∑ l ∈ S, κ l ≤ B) ∧ ∀ l : FinitePlace F, l N.factorial = 1 →
    ∃ (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (t : ℝ), IsNonarchimedean v ∧ 0 < t ∧ (∀ a : F, v (up a) = l a ^ t) ∧
      ∀ w ∈ W, CondSuccCondition v X b w (G w) (t * κ l)

end

def FrameRationalPointCondition_2 : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ C =>
  (∀ X : Frame AlgebraicClosureCarrier K, C.RationalPointInProof F X.x → ∀ γ φ, C.ρ γ (X.D φ) = X.D (C.ρ γ φ)) ∧
  (∀ (r : ℕ) (e : Fin r → K) (a : Fin r → AlgebraicClosureCarrier), LinearIndependent AlgebraicClosureCarrier e → (∀ i, C.RationalPointInProof F (e i)) →
    C.RationalPointInProof F (∑ i, a i • e i) → ∀ i, subalgebraInProof F (a i)) ∧
  ∀ (r : ℕ) (a : Fin r → AlgebraicClosureCarrier) (ψ : Fin r → K), LinearIndependent F a → (∀ i, C.RationalPointInProof F (ψ i)) →
    ∑ i, a i • ψ i = 0 → ∀ i, ψ i = 0
def ArithmeticCondition_327 : Prop := CardInjectiveSupportMonomialPrimes → NumberFieldPlaceCondition → FrameRationalPointCondition_2

def FrameRationalPointCondition_4 : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ (X : Frame AlgebraicClosureCarrier K) (s N : ℕ) (b : Fin s → AlgebraicClosureCarrier),
  BranchPointsPointsDimData C X b N → C.RationalPointInProof F (endInProof_2 X b) ∧ ∀ φ, C.RationalPointInProof F φ → AevalAdjoinSimpleCondition X φ → ∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier,
    (algebraicIndependentEqZero X φ).map (γ : AlgebraicClosureCarrier →+* AlgebraicClosureCarrier) = algebraicIndependentEqZero X φ
def ValCondition_11 : Prop := Val.ModelCondition → FrameRationalPointCondition_4

def FrameRationalPointCondition_3 : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ (X : Frame AlgebraicClosureCarrier K) (s N : ℕ) (b u : Fin s → AlgebraicClosureCarrier),
  BranchPointsPointsDimData C X b N → (∀ (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) i j, γ (b i) = b j → γ (u i) = u j) →
    ∀ η ∈ X.R 2 0, C.RationalPointInProof F η → subalgebraInProof F (evalEqZero X b u η)
def ValCondition_24 : Prop := NumberFieldPlaceCondition → Val.ModelCondition → FrameRationalPointCondition_4 → FrameRationalPointCondition_3

def SpaceContinuousOnCondition : Prop := ∀ (K : Type) [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (X : Frame AlgebraicClosureCarrier K),
  (∀ g w : ℕ, genusImpl AlgebraicClosureCarrier K = g → 2 ≤ g → 2 ≤ w → finrank AlgebraicClosureCarrier (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
    Submodule.span AlgebraicClosureCarrier (.range e) = X.R w 0 → LinearIndependent AlgebraicClosureCarrier e) ∧
  (∀ w i : ℕ, ∀ φ ∈ X.R w 0, φ ^ i ∈ X.R (w * i : ℕ) 0) ∧
  ∀ Y : Frame AlgebraicClosureCarrier K, Y.D X.x ≠ 0 ∧ (∀ u, Y.D u = Y.D X.x * X.D u) ∧ ∀ w : ℕ,
    (∀ φ, φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0) ∧ (∀ A φ, ArithmeticCondition_73 X A w φ → ArithmeticCondition_73 Y A w (φ * Y.D X.x ^ w)) ∧
    ∀ (r : ℕ) (e : Fin r → K), Submodule.span AlgebraicClosureCarrier (.range e) = X.R w 0 →
      Submodule.span AlgebraicClosureCarrier (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0
def ArithmeticHyperbolicCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → SpaceContinuousOnCondition

def FrameFinitePlaceCondition_8 : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ (X Y : Frame AlgebraicClosureCarrier K) (g ν : ℕ) (l : FinitePlace F),
  C.RationalPointInProof F X.x → C.RationalPointInProof F Y.x → DimSubmoduleCondition C X g l ν → DimSubmoduleCondition C Y g l ν
def ArithmeticCondition_267 : Prop := FrameRationalPointCondition_2 → SpaceContinuousOnCondition → FrameFinitePlaceCondition_8

def AbsoluteValueRangeCondition : Prop := ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (e p : ℕ → AlgebraicClosureCarrier) (n : ℕ) (z : AlgebraicClosureCarrier) (t : ℝ), 0 ≤ t → e 0 = 1 →
  (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * p (j - i)) → ∑ j ∈ Finset.range (n + 1), e j * z ^ (n - j) = 0 →
  (∀ i < n, v (p (i + 1)) ≤ t ^ (i + 1)) →
    ((∀ j : ℕ, v j = j) → v z ≤ n * t) ∧ (IsNonarchimedean v → v n.factorial * v z ≤ t)
def ArithmeticCondition_215 : Prop := AbsoluteValueRangeCondition

def FrameConditionPlaceCondition : Prop := FrameCondition_8 fun K _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ Q : PlaceImpl AlgebraicClosureCarrier K, Q.oneLeFinrank 0 X.x →
  Q.val X.x ∉ Set.range b → Q.oneLeFinrank 0 φ ∧ ∃ e : ℕ → AlgebraicClosureCarrier, e 0 = 1 ∧
    (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ (j - i))).eval (Q.val X.x)) ∧
    ∑ j ∈ Finset.range (asIdealEqP X + 1), e j * (Q.val φ * (∏ i, (Q.val X.x - b i)) ^ w) ^ (asIdealEqP X - j) = 0
def ValCondition_13 : Prop := CardInjectiveSupportMonomialPrimes → Val.ModelCondition → FiniteDimensionalCharZeroCondition → FrameConditionPlaceCondition

def NatDegreeENNRealCondition : Prop := ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)
def ArithmeticCondition_333 : Prop := NatDegreeENNRealCondition

def AlgMvPolynomialCondition_5 : Prop := ∀ N m : ℕ, 0 < m → ∃ A : ℝ, 0 ≤ A ∧ NumberFieldCondition_6 fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame AlgebraicClosureCarrier K)
  (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (σ : AlgebraicClosureCarrier →+* ℂ), BranchPointsPointsDimData C Y b N → ∀ φ ∈ X.R m 0, FramePolynomialCondition C X σ m φ →
    ∀ Q : PlaceImpl AlgebraicClosureCarrier K, Q.oneLeFinrank 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A
def ArithmeticSubmoduleMatrixCondition_11 : Prop := Val.ModelCondition → SpaceContinuousOnCondition → AbsoluteValueRangeCondition → FrameConditionPlaceCondition → NatDegreeENNRealCondition → AlgMvPolynomialCondition_5

def FrameConditionAbsoluteValueCondition_3 : Prop := FrameCondition_8 fun K _ _ X _ _ => ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (β : Valuation AlgebraicClosureCarrier ℝ≥0) (N : ℕ),
  ⇑v = logHeightLeFinrank_2 β → asIdealEqP X ≤ N → ∀ c, ∀ ρ > 0, ∀ μ, ValuationAlgebraMapNatTraceDualData β X.x c ρ μ → AlgebraMapIntermediateFieldCondition μ.valuationSubring v ∧
    (∀ a, μ (algebraMap AlgebraicClosureCarrier K a) = β a) ∧ ∀ (w : ℕ) (φ : K),
    (ArithmeticCondition_73 X μ.valuationSubring w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) ≤ 1) ∧
    (ArithmeticCondition_73 X μ.valuationSubring.nonunits w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) < 1)
def ValCondition_26 : Prop := Val.ModelCondition → FrameConditionAbsoluteValueCondition_3

def AlgMvPolynomialCondition_3 : Prop := FrameCondition_8 fun K _ _ X _ b => ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (N m : ℕ), IsNonarchimedean v →
  asIdealEqP X ≤ N → ∀ φ ∈ X.R m 0, (∀ V : ValuationSubring K, AlgebraMapIntermediateFieldCondition V v → ArithmeticCondition_73 X V m φ) → ∀ Q : PlaceImpl AlgebraicClosureCarrier K, Q.oneLeFinrank 0 X.x → ∀ ρ > (0 : ℝ),
    (∀ j, ρ ≤ v (Q.val X.x - b j)) → v N.factorial ^ (N ^ 2 * m + 1) * (v (Q.val φ) * ρ ^ m) ≤ 1
def ArithmeticSubmoduleMatrixCondition_12 : Prop := Val.ModelCondition → AbsoluteValueRangeCondition → FrameConditionPlaceCondition → FrameConditionAbsoluteValueCondition_3 → AlgMvPolynomialCondition_3

def FrameValuationCondition_2 : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ (X : Frame AlgebraicClosureCarrier K) (s N : ℕ) (b : Fin s → AlgebraicClosureCarrier)
  (β : Valuation AlgebraicClosureCarrier ℝ≥0) (p : ℕ) (T : Finset (Set K)) (i : Fin s), BranchPointsPointsDimData C X b N → p ≠ 0 → β p < 1 →
    {ρ | 0 < ρ ∧ ∃ μ, ValuationAlgebraMapNatTraceDualData β X.x (b i) ρ μ ∧ {φ ∈ μ.valuationSubring | C.RationalPointInProof F φ} ∈ T}.Finite
def ValCondition_19 : Prop := Val.ModelCondition → FrameRationalPointCondition_4 → FrameValuationCondition_2

def FrameGenusCondition : Prop := FrameCondition_8 fun K _ _ X _ _ => ∀ (β : Valuation AlgebraicClosureCarrier ℝ≥0) (N w : ℕ), asIdealEqP X ≤ N →
  β N.factorial = 1 → ∀ c, ∀ ρ > 0, ∀ μ, ValuationAlgebraMapNatTraceDualData β X.x c ρ μ → ∀ (θ φ ψ : K) (a a' : AlgebraicClosureCarrier), θ ≠ 0 → μ θ * ρ ≤ 1 →
    μ (φ / θ ^ w) ≤ 1 → μ (ψ / θ ^ w) ≤ 1 → μ (φ / θ ^ w - algebraMap AlgebraicClosureCarrier K a) < 1 →
    μ (ψ / θ ^ w - algebraMap AlgebraicClosureCarrier K a') < 1 → μ (φ * X.D ψ - ψ * X.D φ) * ρ ^ (2 * w + 1) < 1
def ValCondition_7 : Prop := Val.ModelCondition → FrameGenusCondition

def FrameConditionAbsoluteValueCondition_2 : Prop := FrameCondition_8 fun K _ _ X _ b => ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (β : Valuation AlgebraicClosureCarrier ℝ≥0)
  (N w r p : ℕ) (e : Fin r → K), ⇑v = logHeightLeFinrank_2 β → asIdealEqP X ≤ N → v N.factorial = 1 → p ≠ 0 → v p < 1 → 0 < w →
  LinearIndependent AlgebraicClosureCarrier e → Submodule.span AlgebraicClosureCarrier (.range e) = X.R w 0 →
  (∀ j c, ∀ ρ > 0, ∀ μ, ValuationAlgebraMapNatTraceDualData β X.x c ρ μ → μ (e j) * ρ ^ w ≤ 1) →
  (∀ (a : Fin r → AlgebraicClosureCarrier) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, AlgebraMapIntermediateFieldCondition V v ∧
    ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • e j ∈ V) → CondSuccCondition v X b w e 0
def ValCondition_22 : Prop := Val.ModelCondition → FrameConditionAbsoluteValueCondition_2

def FrameFinitePlaceCondition_7 : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ (X : Frame AlgebraicClosureCarrier K) (s N g ν : ℕ) (b : Fin s → AlgebraicClosureCarrier)
  (l : FinitePlace F) (W : Finset ℕ), BranchPointsPointsDimData C X b N → genusImpl AlgebraicClosureCarrier K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) →
  l N.factorial = 1 → DimSubmoduleCondition C X g l ν → ∃ G : ∀ w, Fin (dim g w) → K, (∀ w ∈ W, ∀ j, C.RationalPointInProof F (G w j)) ∧
    ∀ v β, HermiteCondition v l → ⇑v = logHeightLeFinrank_2 β → ValuationCondition β X b W G ν
def ArithmeticCondition_158 : Prop := NumberFieldPlaceCondition → SpaceContinuousOnCondition → FrameConditionAbsoluteValueCondition_3 → FrameValuationCondition_2 → FrameGenusCondition → FrameConditionAbsoluteValueCondition_2 → FrameFinitePlaceCondition_7

def FrameConditionValuationCondition_8 : Prop := FrameCondition_8 fun K _ _ X _ b => ∀ (β : Valuation AlgebraicClosureCarrier ℝ≥0) (W : Finset ℕ) (g ν : ℕ)
  (G G' : ∀ w, Fin (dim g w) → K), 2 ∈ W → ValuationCondition β X b W G ν → (∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) AlgebraicClosureCarrier,
    (∀ i j, β (A i j) < 1) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j) → ValuationCondition β X b W G' ν
def ValCondition_21 : Prop := Val.ModelCondition → FrameConditionValuationCondition_8

def FrameConditionValuationCondition_10 : Prop := FrameCondition_8 fun K _ _ X _ b => ∀ (β : Valuation AlgebraicClosureCarrier ℝ≥0) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : AlgebraicClosureCarrier), 0 < n₀ → Odd n₁ → β q < 1 → ValuationCondition β X b (toNNRealIdentity n₀ n₁) G ν →
    ∀ η ∈ mulEqCol (logHeightLeFinrank_2 β) X n₀ n₁ G q ν, η ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ valuationLtIsAlgebraic (logHeightLeFinrank_2 β) X b 2 η (b i) ρ}.Finite
def ValCondition_14 : Prop := Val.ModelCondition → SpaceContinuousOnCondition → FrameConditionValuationCondition_10

def FrameDimCondition_6 : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ (X : Frame AlgebraicClosureCarrier K) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : F) (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (l : FinitePlace F), C.RationalPointInProof F X.x → HermiteCondition v l →
  (∀ w ∈ toNNRealIdentity n₀ n₁, ∀ j, C.RationalPointInProof F (G w j)) → ∀ η ∈ mulEqCol v X n₀ n₁ G (up q) ν,
    η ∈ gramEqDet (k := AlgebraicClosureCarrier) v {η' ∈ mulEqCol v X n₀ n₁ G (up q) ν | C.RationalPointInProof F η'}
def ArithmeticCondition_231 : Prop := NumberFieldPlaceCondition → FrameRationalPointCondition_2 → FrameDimCondition_6

def FrameDimCondition_2 : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ (P : FinitePlacePrimePrimeData F) (X : Frame AlgebraicClosureCarrier K) (s r N g ν n₀ n₁ : ℕ)
  (b : Fin s → AlgebraicClosureCarrier) (u : Fin r → Fin s → AlgebraicClosureCarrier) (η : ℝ) (G : ∀ w, Fin (dim g w) → K) (q : F)
  (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (β : Valuation AlgebraicClosureCarrier ℝ≥0) (l : FinitePlace F), BranchPointsPointsDimData C X b N → ZModInfFinAbsoluteValueData F b u η →
  0 < n₀ → Odd n₁ → HermiteCondition v l → ⇑v = logHeightLeFinrank_2 β → q ≠ 0 → l q < 1 → (∀ w ∈ toNNRealIdentity n₀ n₁, ∀ j, C.RationalPointInProof F (G w j)) →
  ValuationCondition β X b (toNNRealIdentity n₀ n₁) G ν → MonicCondition v X b n₀ n₁ G (up q) ν u 0 (Real.log (v (up (P.π l / P.p l))))
def ValCondition_30 : Prop := Val.ModelCondition → AbsoluteValueMvPolynomialCondition → FrameRationalPointCondition_3 → FrameConditionValuationCondition_10 → FrameDimCondition_6 → FrameDimCondition_2

def FrameFinitePlaceCondition_6 : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ (X : Frame AlgebraicClosureCarrier K) (s N g ν : ℕ) (b : Fin s → AlgebraicClosureCarrier)
  (l : FinitePlace F) (W : Finset ℕ) (e : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue AlgebraicClosureCarrier ℝ) (t κ : ℝ),
  BranchPointsPointsDimData C X b N → genusImpl AlgebraicClosureCarrier K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → l N.factorial = 1 → DimSubmoduleCondition C X g l ν →
  (∀ w ∈ W, ∀ j, C.RationalPointInProof F (e w j)) → IsNonarchimedean v₀ → 0 < t → 0 ≤ κ → (∀ a : F, v₀ (up a) = l a ^ t) →
  (∀ w ∈ W, CondSuccCondition v₀ X b w (e w) (t * κ)) → ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
    (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧ ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) < Real.exp (-κ)) →
        (∀ w ∈ W, (c w).det ≠ 0) ∧ ∀ v β, HermiteCondition v l → ⇑v = logHeightLeFinrank_2 β → ValuationCondition β X b W (valuationStrictBound e c) ν
def ValCondition_16 : Prop := Val.ModelCondition → FrameRationalPointCondition_2 → SpaceContinuousOnCondition → FrameFinitePlaceCondition_7 → FrameConditionValuationCondition_8 → FrameFinitePlaceCondition_6

def FinrankFrameCondition : Prop := ∀ d : ℕ, ∃ A : ℝ, 0 ≤ A ∧ NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : FinitePlacePrimePrimeData F)
  (X : Frame AlgebraicClosureCarrier K) (s r N g n₀ n₁ : ℕ) (b : Fin s → AlgebraicClosureCarrier) (u : Fin r → Fin s → AlgebraicClosureCarrier) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (ν : FinitePlace F → Fin g), BranchPointsPointsDimData C X b N →
  ZModInfFinAbsoluteValueData F b u η → genusImpl AlgebraicClosureCarrier K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ toNNRealIdentity n₀ n₁, ∀ j, C.RationalPointInProof F (e w j)) →
  valuationPrimes F X b (toNNRealIdentity n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ DimSubmoduleCondition C X g l (ν l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F), q ≠ 0 ∧
    ht (fun _ : Fin g => up q) ≤ A * (B + ∑ l ∈ S, dNotMemAdjoin l + valuationLtOne_5 F + 1) ∧
    (∀ k, ∀ w ∈ toNNRealIdentity n₀ n₁, (c k w).det ≠ 0 ∧
      ∀ i, ht (fun j => up (c k w i j)) ≤ A * (B + ∑ l ∈ S, dNotMemAdjoin l + valuationLtOne_5 F + 1)) ∧
    ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, HermiteCondition v l →
      MonicCondition v X b n₀ n₁ (valuationStrictBound e (c (ν l))) (up q) (ν l) u 0 (Real.log (v (up (P.π l / P.p l))))
def ValCondition_6 : Prop := NumberFieldPlaceCondition → Val.ModelCondition → FrameDimCondition_2 → FrameFinitePlaceCondition_6 → FinrankFrameCondition

structure FormInfFinDimData : Prop where
  form : SpaceContinuousOnCondition
  dimInProof_18 : FrameFinitePlaceCondition_8
  eq : FrameConditionPlaceCondition
  inf : AlgMvPolynomialCondition_5
  fin : AlgMvPolynomialCondition_3
  mulIdentityBranch : FinrankFrameCondition

end Arithmetic.Parshin.PluricanonicalDegree
