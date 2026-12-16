import P.BombieriLangHeights.GeneralTypeModels.IdealCondition

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting NumberField Module Height
open scoped ENNReal

namespace Arithmetic.GeneralTypeModels

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def SmoothChartCondition (X : Model L K) : Prop := ∀ b, Algebra.Smooth L (X.chartImpl b)

def LocalRingCondition (X : Model L K) (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ b q, (O : Set K) = X.localRingImpl b q

def ValuationCondition_12 (O : ValuationSubring K) (π : K) : Prop :=
  π ≠ 0 ∧ ∀ a, O.valuation a < 1 ↔ O.valuation a ≤ O.valuation π

def ComapAlgebraMapCondition (E : IntermediateField L K) (O : ValuationSubring K) (D : ValuationSubring E) (e : ℕ) : Prop :=
  O.comap (algebraMap E K) = D ∧
    ∃ (π : K) (u : E), ValuationCondition_12 O π ∧ ValuationCondition_12 D u ∧ O.valuation (u : K) = O.valuation π ^ e

def arithmeticInProof_52 (X : Model L K) (μ : ValuationSubring K → ℝ≥0∞) (E : IntermediateField L K)
    (D : ValuationSubring E) : ℝ≥0∞ := ⨅ (O) (e : ℕ) (_ : LocalRingCondition X O ∧ ComapAlgebraMapCondition E O D e), e * μ O

def ValuationConditionIsRegularOn (Y : Model L K) (μ : ValuationSubring K → ℝ≥0∞) {p m : ℕ} (ω : PluriForm L K p m) : Prop :=
  ∀ D, LocalRingCondition Y D →
    ∃ (u : K) (a : ℕ), ValuationCondition_12 D u ∧ a + m / μ D ≤ m ∧ IsRegularOn L p m (D : Set K) (u ^ a • ω)

def AtTopDimCondition (Y : Model L K) (μ : ValuationSubring K → ℝ≥0∞) (p : ℕ) : Prop :=
  ∃ (m : ℕ) (ω : Fin (p + 1) → PluriForm L K p m), IndependentRatios L p m ω ∧ ∀ i, ValuationConditionIsRegularOn Y μ (ω i)

def LocalRingCondition_3 {E : IntermediateField L K} (X : Model L K) (Y : Model L E) : Prop :=
  ∀ b q, ∃ c, ∀ i, ((Y.x i / Y.x c : E) : K) ∈ X.localRingImpl b q

def IsAlgebraicCondition_6 (E : IntermediateField L K) : Prop := ∀ x : K, IsAlgebraic E x → x ∈ E

def ModelHasTrdegCondition_3 (E : IntermediateField L K) : Prop := Nonempty (Model L E) ∧ ∃ p, 0 < p ∧ HasTrdeg L E p ∧
  ∀ (X : Model L K) (Y : Model L E), SmoothChartCondition X → SmoothChartCondition Y → LocalRingCondition_3 X Y → AtTopDimCondition Y (arithmeticInProof_52 X 1 E) p

variable (L K) in
def IntermediateFieldCondition_4 : Prop := ∀ E : IntermediateField L K, IsAlgebraicCondition_6 E → ¬ ModelHasTrdegCondition_3 E

def isUnitGtElim (R : Set K) {ι : Type} [Fintype ι] (z : ι → K) : Set K :=
  {w | ∃ c : ι → K, (∀ i, c i ∈ R) ∧ w = ∑ i, c i * z i}

def idealMvPolynomial_11 (X : Model L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chartImpl b)) : Set K :=
  {w | ∃ s a : X.chartImpl b, s ∉ q.asIdeal ∧ a ∈ q.asIdeal ∧ (s : K) * w = a}

structure ModelCountSizeEqnData (X : Model L K) where
  count : ℕ
  size : ℕ
  eqn : Fin count → Fin size → MvPolynomial (Fin (X.M + 1)) L
  deg : Fin count → ℕ
  level : ℕ
  weight : Fin count → ℕ
  valuePos_15 : 0 < level
  homogeneous : ∀ j l, (eqn j l).IsHomogeneous (deg j)
  proper : ∀ j, ∃ l, aeval X.x (eqn j l) ≠ 0

variable (L) in
def existsSubalgebraAlgebraicIndependent {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : K) : PluriForm L K p m :=
  f • (PiTensorProduct.tprod K fun _ => wedgeD L p τ : PluriForm L K p m)

def AdditiveToMulCondition (X : Model L K) (y : Fin (X.M + 1) → L) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e → aeval X.x G = 0 → aeval y G = 0

variable {X : Model L K} (Δ : ModelCountSizeEqnData X)

def kerEqIdeal (b : Fin (X.M + 1)) (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j

structure ValuationCondition_15 (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chartImpl b)) {n : ℕ} (z : Fin n → K)
    (ι : Fin Δ.count → Option (Fin n)) : Prop where
  parameters : isUnitGtElim (X.localRingImpl b q) z = idealMvPolynomial_11 X b q
  distinct : ∀ j j' i, ι j = some i → ι j' = some i → j = j'
  ideal : ∀ j, isUnitGtElim (X.localRingImpl b q) (kerEqIdeal Δ b j) = isUnitGtElim (X.localRingImpl b q) ![(ι j).elim 1 z]

def HasTrdegWeightCondition (n : ℕ) : Prop := HasTrdeg L K n ∧ SmoothChartCondition X ∧ (∀ j, Δ.weight j ≤ Δ.level) ∧
  ∀ b (q : PrimeSpectrum (X.chartImpl b)), q.asIdeal.IsMaximal → ∃ (z : Fin n → K) (ι : _), ValuationCondition_15 Δ b q z ι

def valuationLevel (O : ValuationSubring K) : ℝ≥0∞ := 1 ⊔ ⨆ (j) (_ : ∃ b, (∀ i, X.x i / X.x b ∈ O) ∧
  ∀ l, O.valuation (kerEqIdeal Δ b j l) < 1), (Δ.level : ℝ≥0∞) / Δ.weight j

def ModelHasTrdegCondition_4 (E : IntermediateField L K) : Prop := Nonempty (Model L E) ∧ ∃ p, 0 < p ∧ HasTrdeg L E p ∧
  ∀ Y : Model L E, SmoothChartCondition Y → AtTopDimCondition Y (arithmeticInProof_52 X (valuationLevel Δ) E) p

def IntermediateFieldCondition_3 : Prop := ∀ E : IntermediateField L K, IsAlgebraicCondition_6 E → ¬ ModelHasTrdegCondition_4 Δ E

def ElimCardCondition (R : Set K) {n p m : ℕ} (z : Fin n → K) (ι : Fin Δ.count → Option (Fin n)) (ω : PluriForm L K p m) :
    Prop := ∃ c : (Fin m → Fin p → Fin n) → K, (∀ J, c J ∈ R) ∧ ω = ∑ J, (c J / ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {a : Fin m × Fin p // J a.1 a.2 = i} * (Δ.level - Δ.weight j) / Δ.level)) •
        (PiTensorProduct.tprod K fun e => wedgeD L p (z ∘ J e) : PluriForm L K p m)

def IndependentRatiosPrimeSpectrum (n : ℕ) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios L p m (fun i => existsSubalgebraAlgebraicIndependent L m τ (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.chartImpl b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), ValuationCondition_15 Δ b q z ι ∧ ElimCardCondition Δ (X.localRingImpl b q) z ι (existsSubalgebraAlgebraicIndependent L m τ (f i))

variable {F : Type} [Field F] [Algebra F L]

def AlgebraMapCountCondition_2 [NumberField F] (S : Finset (FinitePlace F)) (y : Fin (X.M + 1) → F) : Prop :=
  AdditiveToMulCondition X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ w ∉ S, ∀ j,
      1 ≤ (⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j ∨ ((⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j *
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤ 1

def AlgebraMapCountCondition (T : Finset F) (y : Fin (X.M + 1) → F) : Prop :=
  AdditiveToMulCondition X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ O : ValuationSubring F,
      (∀ c ∈ T, c ∈ O) → ∀ j b, y b ≠ 0 → (∀ i, y i / y b ∈ O) → (∃ l, 1 ≤ O.valuation (a j l / y b ^ Δ.deg j)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ l, O.valuation (a j l / y b ^ Δ.deg j) ^ Δ.weight j ≤ O.valuation x ^ Δ.level

variable (X) in
def IsDense (P : Set (Fin (X.M + 1) → F)) : Prop := ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e →
  (∀ y ∈ P, aeval (algebraMap F L ∘ y) G = 0) → aeval X.x G = 0

variable (X) in
def LiftRepCondition {E : IntermediateField L K} (Y : Model L E) (y : Fin (X.M + 1) → F) (Q : Fin (Y.M + 1) → L) : Prop :=
  ∃ (e : ℕ) (q : Fin (Y.M + 1) → MvPolynomial (Fin (X.M + 1)) L) (c : K), ∀ i, (q i).IsHomogeneous e ∧
    aeval X.x (q i) = c * (Y.x i : K) ∧ aeval (algebraMap F L ∘ y) (q i) = Q i

variable (X) in
def ProjectivizationAevalCondition {E : IntermediateField L K} (Y : Model L E) (G : MvPolynomial (Fin (Y.M + 1)) L)
    (P : Set (Fin (X.M + 1) → F)) : Prop :=
  {Q : Projectivization L (Fin (Y.M + 1) → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, LiftRepCondition X Y y Q.rep}.Finite

def ProjectivizationAevalCondition_2 {N : ℕ} (G : MvPolynomial (Fin N) L) (P : Set (Fin N → F)) : Prop :=
  {Q : Projectivization L (Fin N → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, ∃ c : L, Q.rep = c • (algebraMap F L ∘ y)}.Finite

def NumberFieldFunctionFieldCondition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K) (F : Type)
  [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y : Fin (X.M + 1) → F | AdditiveToMulCondition X (algebraMap F L ∘ y)} → IntermediateFieldCondition_4 L K

def CharZeroModelCondition_18 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K)
  (E : IntermediateField L K) (Y : Model L E), SmoothChartCondition X → ModelHasTrdegCondition_3 E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
      ProjectivizationAevalCondition X Y G {y : Fin (X.M + 1) → F | AdditiveToMulCondition X (algebraMap F L ∘ y)}

def CharZeroModelCondition_24 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K)
  (Δ : ModelCountSizeEqnData X) (n : ℕ), HasTrdegWeightCondition Δ n →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
    IsDense X {y | AlgebraMapCountCondition_2 Δ S y} → IntermediateFieldCondition_3 Δ) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y | AlgebraMapCountCondition Δ T y} → IntermediateFieldCondition_3 Δ

def CharZeroModelCondition_21 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K)
  (Δ : ModelCountSizeEqnData X) (n : ℕ) (E : IntermediateField L K) (Y : Model L E), HasTrdegWeightCondition Δ n → ModelHasTrdegCondition_4 Δ E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      ProjectivizationAevalCondition X Y G {y | AlgebraMapCountCondition_2 Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      ProjectivizationAevalCondition X Y G {y | AlgebraMapCountCondition Δ T y}

def CharZeroModelCondition_20 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K)
  (Δ : ModelCountSizeEqnData X) (n : ℕ), 0 < n → HasTrdegWeightCondition Δ n → AtTopDimCondition X (valuationLevel Δ) n →
  ∃ (G : MvPolynomial (Fin (X.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval X.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      ProjectivizationAevalCondition_2 G {y | AlgebraMapCountCondition_2 Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      ProjectivizationAevalCondition_2 G {y | AlgebraMapCountCondition Δ T y}

def NumberFieldFinrankCondition_40 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Field K] [Algebra L K]
  (X : Model L K) (Δ : ModelCountSizeEqnData X) (n : ℕ) (E : IntermediateField L K) (Y : Model L E), HasTrdegWeightCondition Δ n →
  ModelHasTrdegCondition_4 Δ E → ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ) (A : Finset L), G.IsHomogeneous g ∧
    aeval Y.x G ≠ 0 ∧ ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra F L], finrank ℚ F = d →
      (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) → ∀ (S : Finset (FinitePlace F)) y (Q : Fin (Y.M + 1) → F),
        AlgebraMapCountCondition_2 Δ S y → LiftRepCondition X Y y (algebraMap F L ∘ Q) → aeval (algebraMap F L ∘ Q) G ≠ 0 → logHeight Q ≤
          C * (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def CharZeroModelCondition_7 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K)
  (Δ : ModelCountSizeEqnData X) (n : ℕ), HasTrdegWeightCondition Δ n →
  (IntermediateFieldCondition_3 Δ ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : _), IndependentRatiosPrimeSpectrum Δ n m τ f) ∧
  ∀ (E : IntermediateField L K) (p : ℕ), Nonempty (Model L E) → HasTrdeg L E p → (ModelHasTrdegCondition_4 Δ E ↔
    ∃ (m : ℕ) (τ : Fin p → E) (f : Fin (p + 1) → E), IndependentRatiosPrimeSpectrum Δ n m (fun i => (τ i : K)) fun i => (f i : K))

def CharZeroModelCondition_13 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K],
  Nonempty (Model L K) → (IntermediateFieldCondition_4 L K ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
    IndependentRatios L p m (fun i => existsSubalgebraAlgebraicIndependent L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
      (∀ a : L, algebraMap L K a ∈ O) → IsRegularOn L p m (O : Set K) (existsSubalgebraAlgebraicIndependent L m τ (f i))) ∧
    (IntermediateFieldCondition_4 L K ↔ ∀ E : IntermediateField L K, ¬ ModelHasTrdegCondition_3 E)

end Arithmetic.GeneralTypeModels
