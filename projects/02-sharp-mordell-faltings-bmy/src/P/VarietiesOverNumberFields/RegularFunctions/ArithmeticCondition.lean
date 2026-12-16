module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Variety

def ValuationSubringAlgebraMapCondition_9 (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K] (b : ι → K) (e : ℕ) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∀ B, 1 ≤ B → (∀ i, O.valuation (b i) ≤ B) →
    O.valuation f ≤ B ^ e

def IsTranscendenceBasisMvPolynomial : Prop := ∀ (k K ι : Type) [Field k] [Field K] [Algebra k K] [Finite ι] (n : ℕ) (τ : Fin n → K)
  (b : ι → K), IsTranscendenceBasis k τ → ∃ (q : MvPolynomial (Fin n) k) (c : ℕ), q ≠ 0 ∧
    ∀ i, ValuationSubringAlgebraMapCondition_9 k τ c (MvPolynomial.aeval τ q * b i)

def AlgebraicIndependentMvPolynomial : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n e : ℕ) (τ : Fin n → K) (f : K),
  AlgebraicIndependent k τ → ValuationSubringAlgebraMapCondition_9 k τ e f → ∃ Q : MvPolynomial (Fin n) k, (∀ i, Q.degreeOf i ≤ e) ∧
    (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K f : K) = MvPolynomial.aeval τ Q

def CharZeroIsTranscendenceBasis_5 : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (b : ι → K), IsTranscendenceBasis k τ → (⊤ : IntermediateField k K).FG → ∃ C : ℕ,
    ∀ (e N : ℕ) (f : Fin N → K), LinearIndependent k f → (∀ j, ValuationSubringAlgebraMapCondition_9 k b e (f j)) → N ≤ C * (e + 1) ^ n

def NumberFieldEqnConditionCondition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (ι : Type) [Finite ι]
  (D : ι → V.Divisor), ∃ (q s : ℕ) (𝒜 : V.Atlas q s), (∀ i, ∃ x, x ∈ (𝒜.U i).1) ∧
    ∀ a i, ∃ f, (D a).EqnCondition_3 (𝒜.U i) f

def NumberFieldCondition_9 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (A : V.Divisor), A.AtTopDimCondition →
  ∃ m σ, A.AlgebraicIndependentDimCondition m σ

def NumberFieldAdjoinCondition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (ι : Type) (t : ι → V.K) (f : V.K),
  f ∈ Algebra.adjoin k (Set.range t) → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F)
    (w : Place F), (∀ j, RegAt P.pt (t j)) → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) →
      RegAt P.pt f ∧ w.norm (P.value f) ≤ w.bound N'

def AffineOpensOpensCondition : Prop := ∀ (k : Type) [Field k] (V : Variety k) (U : V.X.affineOpens) (W : V.X → V.X.Opens),
  (∃ x, x ∈ U.1) → (∀ x, x ∈ W x) → ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K),
    (∀ a, ∀ y ∈ U.1, RegAt y (g a) ∧ RegAt y (c a) ∧ (IsUnitAt y (g a) → y ∈ W (x a))) ∧
    ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → RegAt y f) →
      ∃ e : ℕ, ∀ y ∈ U.1, RegAt y (g a ^ e * f)

def NumberFieldAffineOpensCondition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (D : V.Divisor) (l : V.LocalHeight)
  (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), D.IsWeilFunction l → D.EqnCondition_3 U f →
  IdealMvPolynomialAevalEqZeroLinear U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F),
    P.pt ∈ U.1 → P.pt ∉ D.supportIdentity_2 → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) →
      |l F P w + Real.log (w.norm (P.value f))| ≤ Real.log (w.bound N')

def NumberFieldPointCondition_4 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (D : V.Divisor) (l : V.LocalHeight),
  D.IsWeilFunction l → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ D.supportIdentity_2 →
    (l F P).support.Finite

def ClosedsSupportIdentityCondition : Prop := ∀ (k : Type) [Field k] (V : Variety k),
  (∀ Φ : Set V.K, Φ.Finite → 0 ∉ Φ → ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, IsUnitAt x f) ∧
  (∀ D : V.Divisor, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.supportIdentity_2 ⊆ Z) ∧
  ∀ (ι : Type) [Finite ι] (Z : ι → Closeds V.X), (∀ i, Z i ≠ ⊤) → ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z'

def NumberFieldBelowCondition : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Place k)), ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (T : Finset (Place F)), (∀ w ∈ T, ∃ v ∈ S, w.LiesOver v) →
    ∑ w ∈ T, w.logNorm ≤ C * finrank k F

def ArithmeticCondition_82 : Prop := IsTranscendenceBasisMvPolynomial → AlgebraicIndependentMvPolynomial → CharZeroIsTranscendenceBasis_5
def ArithmeticCondition_15 : Prop := NumberFieldIntermediateField_5 → AffineOpensCondition → IsDomainIsFractionRingCondition → AffineOpensDimCondition → NumberFieldEqnConditionCondition
def ArithmeticCondition_34 : Prop := CharZeroIsTranscendenceBasis_5 → NumberFieldEqnConditionCondition → NumberFieldDimCondition → ValuationSubringAlgebraMapCondition_7 → NumberFieldCondition_9
def ArithmeticCondition_175 : Prop := NumberFieldPlaceCondition → NumberFieldAdjoinCondition
def ArithmeticCondition_33 : Prop := NumberFieldPlaceCondition → NumberFieldAdjoinCondition → AffineOpensOpensCondition → NumberFieldAffineOpensCondition
def ArithmeticCondition_147 : Prop := NumberFieldPlaceCondition → NumberFieldPointCondition_4
def ArithmeticCondition_307 : Prop := NumberFieldPlaceCondition → NumberFieldBelowCondition
def ArithmeticCondition_9 : Prop := NumberFieldPlaceCondition → NumberFieldEqnConditionCondition → NumberFieldCondition_9 → NumberFieldDimCondition → RankDimCondition → NumberFieldCharZeroCondition →
  NumberFieldAdjoinCondition → NumberFieldAffineOpensCondition → ClosedsSupportIdentityCondition → ∀ G₀, NumberFieldPointCondition G₀ → ∀ G,
    (NumberFieldPointCondition_2 G → NumberFieldClosedsCondition) ∧ (NumberFieldPointCondition_5 G → NumberFieldClosedsCondition_4)
def ArithmeticCondition_57 : Prop := NumberFieldPlaceCondition → NumberFieldPointCondition_4 → ClosedsSupportIdentityCondition → NumberFieldBelowCondition →
  (NumberFieldClosedsCondition → NumberFieldClosedsCondition_3 ∧ NumberFieldClosedsCondition_2) ∧ (NumberFieldClosedsCondition_4 → NumberFieldClosedsCondition_5)

end Arithmetic.CompleteVarieties
