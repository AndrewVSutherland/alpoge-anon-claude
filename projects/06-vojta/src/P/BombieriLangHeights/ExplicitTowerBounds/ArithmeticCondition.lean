module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.DivisorialModels
open Fintype (card)

structure MatrixUpdateCondition (a : ℕ) (G : ℕ → ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop where
  quot : ∀ (g : ℕ) (ι : Type) [Fintype ι] (w : ι → K) (x : K), card ι ≤ (a + 2) ^ 2 → (∀ l, AlgOfSize g z (w l)) →
    QuotOfSize g w x → AlgOfSize (G g) z x
  base : ∀ (g : ℕ) (ι : Type) [Fintype ι] (y : ι → K) (x : K), AlgebraicIndependent ℚ y → (∀ l, AlgOfSize g z (y l)) →
    AlgOfSize g z x → IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x → AlgOfSize (G g) y x
  det : ∀ (g : ℕ) (M : Matrix (Fin n) (Fin n) K), (∀ i j, AlgOfSize g z (M i j)) → AlgOfSize (G g) z M.det
  deriv : ∀ (g : ℕ) (D : Derivation ℚ K K) (x : K), (∀ i, AlgOfSize g z (D (z i))) → AlgOfSize g z x →
    AlgOfSize (G g) z (D x)

structure lamInProof (a : ℕ) (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  matrixEqFinitePlace : ∀ b, (a + b + 2) ^ 4 ≤ G b
  algOfSizeNatAbs : SizeCalculus.AlgOfSizeNatAbsCondition G
  field : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), IsTranscendenceBasis ℚ z → n ≤ a →
    MatrixUpdateCondition a G z
  root : LangImpl.NumberFieldPolynomialCondition G
  height : NumberFieldQuotOfSizeCondition G

def MatrixTranslateIsSymmPhaseCases (a : ℕ) (G G' : ℕ → ℕ) : Prop := lamInProof a G ∧ ∀ b, G^[99] b ≤ G' b

def IsTranscendenceBasisAlgOfSize (a g : ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop :=
  IsTranscendenceBasis ℚ z ∧ n ≤ a ∧ ∃ s ≤ a, ∃ w : Fin s → K, (∀ l, AlgOfSize g z (w l)) ∧ gen w = ⊤

def IsTranscendenceBasisCondition (a : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  IsTranscendenceBasis ℚ (P.x ∘ T) ∧ P.n ≤ a ∧ P.M + 1 ≤ a

def IdealMvPolynomialCutMoveData {M ι : Type} [Field M] [CharZero M] (O : ValuationSubring M) (S : Set M) (ξ : ι → M)
    (R : Subalgebra ℚ M) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ S, s ∈ O → s ∈ R) ∧ ∀ D : Derivation ℚ M M, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
    (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ S, IsIntegral R (D s / s)

def DependentCardCondition (s : ℕ) {M : Type} [Field M] {n : ℕ} (t α : Fin n → M) : Prop :=
  ∀ i, AlgOfSize s (fun j : Set.Iio i => t j) (α i)

def CharZeroAlgebraicIndependent : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (g : ℕ) (y : τ → K), AlgebraicIndependent ℚ y →
  {f | AlgOfSize g y f}.Finite ∧ {f | AlgOfSize g y f}.ncard ≤ 2 ^ (g + 2) ^ (card τ + 3)

def CharZeroValuationSubringCondition_28 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (n s : ℕ) (t α : Fin n → M)
  (D : Fin n → Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → AlgebraicIndependent ℚ t → ArithmeticCondition_11 D t →
  DependentCardCondition s t α → DerivationCharZeroTheory.matrixDet D (t - α) ≠ 0 ∧ ∃ p : Fin n → MvPolynomial (Fin n) ℤ,
    (∀ i, Bounded (s * s + s) (p i)) ∧
      O.valuation (DerivationCharZeroTheory.matrixDet D (t - α)) ≤ O.valuation (DerivationCharZeroTheory.matrixDet D fun i => aeval t (p i))

variable (a : ℕ) (G : ℕ → ℕ)

def AppSubMatrixDistribSMulData : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), IsTranscendenceBasisAlgOfSize a g z →
  AlgebraicIndependent ℚ z' → (∀ l, AlgOfSize g z (z' l)) → IsTranscendenceBasisAlgOfSize a (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (AlgOfSize h z x → AlgOfSize (G h) z' x) ∧ (AlgOfSize h z' x → AlgOfSize (G h) z x)

def IsHomogeneousGenCondition_2 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), IsTranscendenceBasisAlgOfSize a g z →
  ∃ y W, MonicSubalgebraMetricCondition z y W ∧ NatDegreeBoundedDegreeCondition (G g) W ∧ AlgOfSize (G g) z y

def CharZeroValuationSubringCondition_30 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasisAlgOfSize a g z → ArithmeticCondition_11 D z → ArithmeticCondition_2 O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, AlgOfSize (G g) z x → ∀ j, D j x ∈ O) → ∃ O', IsDivisorialAlgOfSizeCondition g z D O O'

def DerivationIntermediateFieldCondition : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), IsTranscendenceBasisAlgOfSize a g z → ArithmeticCondition_11 D z → ArithmeticCondition_2 O z → c ≠ 0 → AlgOfSize g z c →
  O.valuation c < 1 → (∀ x ∈ O, AlgOfSize (G g) z x → ∀ j, D j x ∈ O) → ∃ O', IsDivisorialAlgOfSizeCondition g z D O O'

def PairValuationSubringCondition_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), IsTranscendenceBasisCondition a P T → AlgOfSizeValuationSubringCondition g P T e t b → ArithmeticCondition_2 O t →
  OrthonormalCondition g P T u → (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.matrixDet u ^ e) ∨
    ∃ u', OrthonormalCondition (G g) P T u' ∧ (∀ l, O.valuation (u' l) = 1) ∧
      O.valuation (P.matrixDet u) < O.valuation (P.matrixDet u')

def CharZeroIsAlgClosedCondition_27 : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [Fintype γ] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M) (e : γ → Fin n) (ξ : ι → M) (R : Subalgebra ℚ M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t →
  n ≤ a → Function.Injective e → IdealMvPolynomialCutMoveData O {x | QuotOfSize (G g) (t ∘ e) x} ξ R →
    ∃ R', IdealMvPolynomialCutMoveData O {x | AlgOfSize g (t ∘ e) x} ξ R'

def IsAlgClosedValuationSubringCondition_5 : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [IsAlgClosed M] [Fintype γ] (O : ValuationSubring M)
  (g : ℕ) (c : Option γ → M) (ξ : ι → M) (R : Subalgebra ℚ M), AlgebraicIndependent ℚ c →
  IdealMvPolynomialCutMoveData O {x | AlgOfSize (G g) (c ∘ some) x} ξ R → ∃ α R', AlgOfSize (G g) (c ∘ some) α ∧
    IdealMvPolynomialCutMoveData O {x | QuotOfSize g c x} (fun o : Option ι => o.elim (c none - α) ξ) R'

def CharZeroIsAlgClosedCondition_95 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t → n ≤ a →
    ∃ α R, DependentCardCondition (G g) t α ∧ IdealMvPolynomialCutMoveData O {x | AlgOfSize g t x} (t - α) R

def AlgOfSizeValuationSubringCondition_2 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s n : ℕ} (t : Fin s → P.K)
    (b : Fin n → P.K) : Prop :=
  AlgebraicIndependentAlgOfSize g P T ∧ HeightBounds.ArithmeticEffectiveFormCondition P T ∧ e ≤ g ∧ (∀ j, AlgOfSize g (P.x ∘ T) (t j)) ∧
    (∀ i, AlgOfSize g (P.x ∘ T) (b i)) ∧ (∃ i, b i ≠ 0) ∧ ∀ O : ValuationSubring P.K, IsDivisorial ℚ P.n O →
      ArithmeticCondition_2 O t → ∃ u i, 1 ≤ O.valuation (b i * P.matrixDet u ^ e)

def PairValuationSubringCondition : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s n : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), IsTranscendenceBasisCondition a P T → AlgOfSizeValuationSubringCondition_2 g P T e t b → ∀ O : ValuationSubring P.K, ArithmeticCondition_2 O t →
    ∃ u i, OrthonormalCondition (G g) P T u ∧ 1 ≤ O.valuation (b i * P.matrixDet u ^ e)

def DerivationConditionCondition : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → AppSubMatrixDistribSMulData a G'
def ArithmeticCondition_10 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → IsHomogeneousGenCondition_2 a G'
def LiftCondition_39 : Prop := CharZeroValuationSubringCondition_8 → CharZeroValuationSubringCondition_13 → FiniteDimensionalSubalgebraCondition → CharZeroTrdegCondition_2 → CharZeroValuationSubringCondition_12 → RingAutAlgebraicNumbersCondition →
  CharZeroDerivationCondition_13 → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → IsHomogeneousGenCondition_2 a G → CharZeroValuationSubringCondition_30 a G'
def ArithmeticAbelianHeightsCondition_19 : Prop := CharZeroValuationSubringCondition_8 → EtaleCoordinatesAlgOfSizeCondition → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → AppSubMatrixDistribSMulData a G → CharZeroValuationSubringCondition_30 a G → DerivationIntermediateFieldCondition a G'
def LiftCondition_32 : Prop := EtaleCoordinatesAlgOfSizeCondition → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → AppSubMatrixDistribSMulData a G → DerivationIntermediateFieldCondition a G → PairValuationSubringCondition_2 a G'
def ArithmeticCondition_78 : Prop := (CharZeroIntermediateFieldCondition_4.CharZeroSubalgebraCondition_2 fun _ _ _ _ => True) → CharZeroAlgebraicIndependent → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' →
  CharZeroIsAlgClosedCondition_27 a G'
def LiftCondition_70 : Prop := CharZeroAlgebraicIndependent → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → IsAlgClosedValuationSubringCondition_5 G'
def LamCondition_20 : Prop := ∀ a G G', lamInProof a G → (∀ b, G^[2 * a + 1] b ≤ G' b) → CharZeroIsAlgClosedCondition_27 a G → IsAlgClosedValuationSubringCondition_5 G →
  CharZeroIsAlgClosedCondition_95 a G'
def ArithmeticCondition_261 : Prop := SpaceAnalyticAtCondition.CharZeroDerivationCondition_2 → EtaleCoordinatesAlgOfSizeCondition → IdealSheafHeights.CharZeroMvPolynomialCondition_7 → CharZeroValuationSubringCondition_28 → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' →
  CharZeroIsAlgClosedCondition_95 a G → PairValuationSubringCondition a G'

end Arithmetic.TowerFactorials
