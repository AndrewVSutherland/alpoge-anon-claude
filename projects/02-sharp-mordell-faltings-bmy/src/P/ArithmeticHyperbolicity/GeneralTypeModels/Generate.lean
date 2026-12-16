import P.BombieriLangHeights.GeneralTypeModels.IsDense

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting IntermediateField
open scoped ENNReal

namespace Arithmetic.GeneralTypeModels

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def LinearIndependentCondition (O : ValuationSubring K) {r : ℕ} (z : Fin r → K) : Prop :=
  ∀ P : MvPolynomial (Fin r) L, P ≠ 0 → O.valuation (aeval z P) = 1

def ValuationConditionValuationCondition (O : ValuationSubring K) (π : K) : Prop :=
  ValuationCondition_12 O π ∧ ∀ a, a ≠ 0 → ∃ j : ℤ, O.valuation a = O.valuation π ^ j

def ArithmeticHeightTransferCondition (Y' Y : Model L K) : Prop := ∀ b', ∃ b, Y.chartImpl b ≤ Y'.chartImpl b'

def ComapAlgebraMapCondition_3 (X : Model L K) {E : IntermediateField L K} (Y : Model L E) : Prop := ∀ O, LocalRingCondition X O →
  O.comap (algebraMap E K) = ⊤ ∨ LocalRingCondition Y (O.comap (algebraMap E K))

def DetIdentityCondition {n : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K) : Prop := (∀ a i, D a (z i) = if a = i then 1 else 0) ∧
  ∀ w, KaehlerDifferential.D L K w = ∑ i, D i w • KaehlerDifferential.D L K (z i)

def adjugateEqPerm {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) : K := (Matrix.of fun a i => D a (y i)).det

def matrixDependent {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) : K := (Matrix.of fun a i => D a (u i) / u i).det

namespace ModelCountSizeEqnData
variable {X : Model L K} (Δ : ModelCountSizeEqnData X)

variable (X) in
def empty : ModelCountSizeEqnData X :=
  ⟨0, 0, fun j => j.elim0, fun j => j.elim0, 1, fun j => j.elim0, one_pos, fun j => j.elim0, fun j => j.elim0⟩

def GroundMvPolynomialMonicDownData (O : ValuationSubring K) (j : Fin Δ.count) (z : K) : Prop := ∃ b l, (∀ i, X.x i / X.x b ∈ O) ∧
  O.valuation z = O.valuation (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) ∧
    ∀ l', O.valuation (aeval X.x (Δ.eqn j l')) ≤ O.valuation (aeval X.x (Δ.eqn j l))

def RelIndexCondition {p m : ℕ} (O : ValuationSubring K) (ω : PluriForm L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K) (lab : Fin t → Fin m → Fin p → Option (Fin Δ.count)),
    (∀ a e i, (lab a e i).elim (O.valuation (z a e i) = 1) fun j => Δ.GroundMvPolynomialMonicDownData O j (z a e i) ∨
      (Δ.weight j = 0 ∧ ∃ x, Δ.GroundMvPolynomialMonicDownData O j x ∧ O.valuation x < 1)) ∧
    (∀ a, O.valuation (c a) ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z a e i) ^ (lab a e i).elim 0 Δ.weight) ∧
      ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD L p (z a e) : PluriForm L K p m)

def IndependentRatiosValuationSubring {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios L p m (fun i => existsSubalgebraAlgebraicIndependent L m τ (f i)) ∧
    ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → Δ.RelIndexCondition O (existsSubalgebraAlgebraicIndependent L m τ (f i))

end ModelCountSizeEqnData

def CharZeroModelCondition_14 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K)
  (Δ : ModelCountSizeEqnData X) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.IndependentRatiosValuationSubring m τ f →
  AlgebraicIndependent L τ ∧ (∀ i, IsAlgebraic (adjoin L (Set.range τ)) (f i)) ∧
  ∃ D : Fin p → Derivation L K K, (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
    ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ adjoin L (Set.range τ ∪ Set.range f)) ∧ matrixDependent D u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / matrixDependent D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧ (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.GroundMvPolynomialMonicDownData O j x ∧ y = x ^ Δ.weight j))

def MvPolynomialPosHomogeneousTrueData : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ τ : Fin p → K, AlgebraicIndependent L τ →
    ∃ D : Fin p → Derivation L K K, ∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
  (∀ τ : Fin p → K, IsTranscendenceBasis L τ →
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (τ i)) = ⊤ ∧
      ∀ (m : ℕ) (ω : PluriForm L K p m), ∃ f, ω = existsSubalgebraAlgebraicIndependent L m τ f) ∧
  ∀ (m : ℕ) (D : Fin p → Derivation L K K), ∃ ev : PluriForm L K p m →ₗ[K] K, ∀ z : Fin m → Fin p → K,
    ev (PiTensorProduct.tprod K fun e => wedgeD L p (z e)) = ∏ e, adjugateEqPerm D (z e)

def CharZeroModelCondition_12 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : Model L K),
  ∃ Y' : Model L K, SmoothChartCondition Y' ∧ ArithmeticHeightTransferCondition Y' Y

def SmoothEtaleChart : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K) (n : ℕ),
  HasTrdeg L K n → SmoothChartCondition X → ∀ b, PrimeSpectrumIsRegularLocalRing n (X.chartImpl b)

def DepthSizeDepthCondition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K) (n : ℕ) b
  (q : PrimeSpectrum (X.chartImpl b)), HasTrdeg L K n → SmoothChartCondition X → q.asIdeal.IsMaximal →
    ∃ z : Fin n → K, isUnitGtElim (X.localRingImpl b q) z = idealMvPolynomial_11 X b q

def GenerateImpl : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K) (n : ℕ) b
  (q : PrimeSpectrum (X.chartImpl b)) (z : Fin n → K), q.asIdeal.IsMaximal → isUnitGtElim (X.localRingImpl b q) z = idealMvPolynomial_11 X b q →
    ∀ w ∈ X.localRingImpl b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.localRingImpl b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)

def ModelHasTrdegCondition_2 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K], Nonempty (Model L K) → ∃ n, HasTrdeg L K n

def AlgebraMapCondition_3 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : Model L K) (O : ValuationSubring K),
  (∀ a : L, algebraMap L K a ∈ O) → ∃ (b : _) (q : PrimeSpectrum (X.chartImpl b)), q.asIdeal.IsMaximal ∧ X.localRingImpl b q ⊆ O

def UnitIsUnitPosEuclideanDomainData : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : Model L K) (O : ValuationSubring K),
  LocalRingCondition X O → (∀ a : L, algebraMap L K a ∈ O) ∧ ∃ π, ValuationConditionValuationCondition O π

def MvPolynomialPrimeCondition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K) (n : ℕ)
  (O : ValuationSubring K), HasTrdeg L K n → SmoothChartCondition X → LocalRingCondition X O → IsDivisorial L n O

def IsDomainIsNoetherianRingCondition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K) (n : ℕ) b
  (q : PrimeSpectrum (X.chartImpl b)) (w : K), HasTrdeg L K n → SmoothChartCondition X →
  (∀ (O : ValuationSubring K) p, O ≠ ⊤ → p ≤ q → (O : Set K) = X.localRingImpl b p → w ∈ O) → w ∈ X.localRingImpl b q

def ModelValuationCondition_3 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : Model L K) (a : K), a ≠ 0 →
  {O | LocalRingCondition X O ∧ O.valuation a ≠ 1}.Finite

def ModelOnBaseAlgebraMapRedData : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K) (n p : ℕ)
  (O : ValuationSubring K), HasTrdeg L K n → HasTrdeg L E p → IsDivisorial L n O → O.comap (algebraMap E K) ≠ ⊤ →
    IsDivisorial L p (O.comap (algebraMap E K))

def OpensIsAffineOpenCondition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (Y : Model L K) (T : Finset K),
  ∃ Y' : Model L K, ArithmeticHeightTransferCondition Y' Y ∧ ∀ b, ∀ z ∈ T, z ∈ Y'.chartImpl b ∨ z⁻¹ ∈ Y'.chartImpl b

def InrInlCarrier : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ) (O : ValuationSubring K)
  (y : Fin p → K), HasTrdeg L K p → O ≠ ⊤ → (∀ a : L, algebraMap L K a ∈ O) → (∀ i, y i ∈ O) →
    ∃ (P : MvPolynomial (Fin p) L) (i : Fin p), O.valuation (aeval y P) < 1 ∧ O.valuation (aeval y (pderiv i P)) = 1

def FiniteTypeIsAdmissibleCondition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : Model L K) (p : ℕ) b
  (O : ValuationSubring K) (z : Fin (p - 1) → K), HasTrdeg L K p → SmoothChartCondition Y → O ≠ ⊤ → (∀ a ∈ Y.chartImpl b, a ∈ O) →
  LinearIndependentCondition L O z → (∀ i, ∃ g ∈ Y.chartImpl b, ∃ h ∈ Y.chartImpl b, O.valuation h = 1 ∧ z i = g / h) → LocalRingCondition Y O

def CharZeroModelCondition_30 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K)
  (E : IntermediateField L K) (Y : Model L E) (n p : ℕ), HasTrdeg L K n → HasTrdeg L E p → SmoothChartCondition X →
  ∃ T : Finset K, 0 ∉ T ∧ ∀ O, LocalRingCondition X O → (∀ a ∈ T, O.valuation a = 1) →
    (∀ i, O.valuation (Y.x i : K) = 1) ∧ ∃ σ : Fin (p - 1) → Fin (Y.M + 1), LinearIndependentCondition L O fun i => (Y.x (σ i) : K)

def CharZeroModelCondition_2 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K)
  (E : IntermediateField L K), SmoothChartCondition X → Nonempty (Model L E) → ∃ Y : Model L E, SmoothChartCondition Y ∧ ComapAlgebraMapCondition_3 X Y

def EtaleCoordinates_2 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K) (n : ℕ) b
  (q : PrimeSpectrum (X.chartImpl b)) (z : Fin n → K), HasTrdeg L K n → q.asIdeal.IsMaximal →
  isUnitGtElim (X.localRingImpl b q) z = idealMvPolynomial_11 X b q → ∃ D : Fin n → Derivation L K K, DetIdentityCondition D z ∧
    ∀ p ≤ q, ∀ i, ∀ w ∈ X.localRingImpl b p, D i w ∈ X.localRingImpl b p

def ValuationSubringValuationIdentity_2 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n p m : ℕ)
  (D : Fin n → Derivation L K K) (z : Fin n → K) (τ : Fin p → K) (f : K), DetIdentityCondition D z → existsSubalgebraAlgebraicIndependent L m τ f =
    ∑ J : Fin m → Fin p → Fin n, ((f * ∏ e, adjugateEqPerm (D ∘ J e) τ) / (p.factorial : K) ^ m) •
      (PiTensorProduct.tprod K fun e => wedgeD L p (z ∘ J e) : PluriForm L K p m)

def MvPolynomialReflMoveIntegerCases : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p : ℕ)
  (τ y : Fin p → E), IsTranscendenceBasis L τ → ∃ j : E, wedgeD L p y = j • wedgeD L p τ ∧
    ∀ D : Fin p → Derivation L K K, adjugateEqPerm D (fun i => (y i : K)) = j * adjugateEqPerm D fun i => (τ i : K)

def CharZeroIntermediateFieldCondition_23 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (f : Fin (p + 1) → E), AlgebraicIndependent L τ → (IndependentRatios L p m (fun i => existsSubalgebraAlgebraicIndependent L m τ (f i)) ↔
    IndependentRatios L p m fun i => existsSubalgebraAlgebraicIndependent L m (fun a => (τ a : K)) (f i : K))

def CharZeroIntermediateFieldCondition_52 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (g : E) (S : Set E), IsTranscendenceBasis L τ → IsRegularOn L p m S (existsSubalgebraAlgebraicIndependent L m τ g) →
  ∃ (t : ℕ) (c : Fin t → E) (y : Fin t → Fin m → Fin p → E), (∀ a, c a ∈ S) ∧ (∀ a e i, y a e i ∈ S) ∧
    ∀ D : Fin m → Fin p → Derivation L K K,
      g * ∏ e, adjugateEqPerm (D e) (fun i => (τ i : K)) = ∑ a, c a * ∏ e, adjugateEqPerm (D e) fun i => (y a e i : K)

def Order : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p e : ℕ)
  (O : ValuationSubring K) (π : K) (u : E) (D : Fin p → Derivation L K K) (y : Fin p → E), HasTrdeg L E p →
  (∀ a : L, algebraMap L K a ∈ O) → ValuationCondition_12 O π → ValuationCondition_12 (O.comap (algebraMap E K)) u →
  O.valuation (u : K) = O.valuation π ^ e → (∀ a, ∀ w ∈ O, D a w ∈ O) → (∀ i, (y i : K) ∈ O) →
    O.valuation (adjugateEqPerm D fun i => (y i : K)) * O.valuation π ≤ O.valuation (u : K) ∧
      ((∀ a, D a π = 0) → O.valuation (adjugateEqPerm D fun i => (y i : K)) ≤ O.valuation (u : K))

def CharZeroModelCondition_26 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K)
  (Δ : ModelCountSizeEqnData X) (n : ℕ) b (q : PrimeSpectrum (X.chartImpl b)) (z : Fin n → K) ι (D : Fin n → Derivation L K K)
  (O : ValuationSubring K), ValuationCondition_15 Δ b q z ι → DetIdentityCondition D z → LocalRingCondition X O → X.localRingImpl b q ⊆ O →
  (∀ a, ∀ w ∈ O, D a w ∈ O) → valuationLevel Δ O = 1 ∨
    ∃ j i, ι j = some i ∧ ValuationCondition_12 O (z i) ∧ valuationLevel Δ O = (Δ.level : ℝ≥0∞) / Δ.weight j

def CharZeroModelCondition_15 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K) (Δ : ModelCountSizeEqnData X)
  (n p m : ℕ) (E : IntermediateField L K) (Y : Model L E) (τ : Fin p → E) (g : E) b (q : PrimeSpectrum (X.chartImpl b))
  (z : Fin n → K) ι, HasTrdegWeightCondition Δ n → ComapAlgebraMapCondition_3 X Y → IsTranscendenceBasis L τ →
  ValuationConditionIsRegularOn Y (arithmeticInProof_52 X (valuationLevel Δ) E) (existsSubalgebraAlgebraicIndependent L m τ g) → q.asIdeal.IsMaximal →
  ValuationCondition_15 Δ b q z ι → ElimCardCondition Δ (X.localRingImpl b q) z ι (existsSubalgebraAlgebraicIndependent L m (fun a => (τ a : K)) (g : K))

def ModelPrimeSpectrumCondition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : Model L K) (Δ : ModelCountSizeEqnData X)
  (n p m : ℕ) b (q : PrimeSpectrum (X.chartImpl b)) (z : Fin n → K) ι (ω : PluriForm L K p m) (O : ValuationSubring K),
  (∀ j, Δ.weight j ≤ Δ.level) → ValuationCondition_15 Δ b q z ι → ElimCardCondition Δ (X.localRingImpl b q) z ι ω → X.localRingImpl b q ⊆ O →
    Δ.RelIndexCondition O ω

def CharZeroMvPolynomialCondition_7 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K) (u c : K)
  (w : Fin p → K), ValuationConditionValuationCondition O u → (∀ i, w i ≠ 0) → O.valuation c ≤ O.valuation u ^ m →
    IsRegularOn L p m (O : Set K) (existsSubalgebraAlgebraicIndependent L m w (c / (∏ i, w i) ^ m))

def CharZeroModelCondition_10 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K)
  (Δ : ModelCountSizeEqnData X) (p m : ℕ) (E : IntermediateField L K) (Y : Model L E) (τ : Fin p → E) (f : Fin (p + 1) → E),
  HasTrdeg L E p → Δ.IndependentRatiosValuationSubring m (fun a => (τ a : K)) (fun i => (f i : K)) →
    ∀ i, ValuationConditionIsRegularOn Y (arithmeticInProof_52 X (valuationLevel Δ) E) (existsSubalgebraAlgebraicIndependent L m τ (f i))

def IntermediateFieldModelCondition_2 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (Model L K) → Nonempty (Model L E)

def FractionRingSubalgebraOpensCarrier : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K) (Δ : ModelCountSizeEqnData X)
  (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.IndependentRatiosValuationSubring m τ f → ∃ (E : IntermediateField L K)
    (τ₀ : Fin p → E) (f₀ : Fin (p + 1) → E), Nonempty (Model L E) ∧ IsAlgebraicCondition_6 E ∧
      IsTranscendenceBasis L τ₀ ∧ (∀ a, (τ₀ a : K) = τ a) ∧ ∀ i, (f₀ i : K) = f i

def CharZeroModelCondition_23 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K)
  (E : IntermediateField L K), ModelHasTrdegCondition_3 E → ModelHasTrdegCondition_4 (ModelCountSizeEqnData.empty X) E

def CharZeroModelCondition_5 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : Model L K) (Δ : ModelCountSizeEqnData X)
  (n p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), HasTrdegWeightCondition Δ n →
    (IndependentRatiosPrimeSpectrum Δ n m τ f ↔ Δ.IndependentRatiosValuationSubring m τ f)

def CharZeroTranscendentalCondition_16 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (t : K), Transcendental L t →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → O.valuation (t ^ 6 - 1) < 1 →
    ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) → ModelHasTrdegCondition_3 (adjoin L {t})

end Arithmetic.GeneralTypeModels
