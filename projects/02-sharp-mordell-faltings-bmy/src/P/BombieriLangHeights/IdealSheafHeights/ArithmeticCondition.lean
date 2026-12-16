module
public import P.AbcPolynomialMethod.AbcStatements.ExplicitInequalities
public import P.VarietiesOverNumberFields.RegularFunctions.PointConditionCondition
public import P.BombieriLangHeights.IdealSheafHeights.ExplicitInequalities

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights
open AbcStatement AlgebraicGeometry NumberField Module IsLocalRing Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.V.SchemeSetting Variety

def CharZeroMvPolynomialCondition_7 : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (R : Subalgebra ℚ M) (D : ι → Derivation ℚ M M) (H ρ : M), IsTranscendenceBasis ℚ τ →
  (⊤ : IntermediateField ℚ K).FG → Algebra.IsAlgebraic K M → (∀ x : M, IsAlgebraic R x) → R.FG →
  (∀ j, ∀ r ∈ R, IsIntegral R (D j r)) → H ∈ R → H ≠ 0 → (∀ j, IsIntegral R (D j H / H)) → IsIntegral R (H * ρ) →
  ¬ IsIntegral R ρ → ∃ O : ValuationSubring M, IsDivisorial ℚ n (O.comap (algebraMap K M)) ∧ (∀ r ∈ R, r ∈ O) ∧ ρ ∉ O ∧
    ∀ j (x : K), D j (algebraMap K M x) / algebraMap K M x ∈ O

def CharZeroValuationSubringCondition_24 : Prop := ∀ (K M : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] (n : ℕ)
  (O : ValuationSubring M), Algebra.IsAlgebraic K M → IsDivisorial ℚ n O → IsDivisorial ℚ n (O.comap (algebraMap K M))

def NumberFieldCharZeroCondition_5 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (O : ValuationSubring K), IsDivisorial ℚ n O → IsDivisorial k n O

def NumberFieldAffineOpensCondition_4 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (U : V.X.affineOpens) (s n : ℕ)
  (t : Fin s → V.K) (τ : Fin V.dim → V.K) (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.Divisor)
  (φ κ : V.K) (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin n → V.K), (∃ x, x ∈ U.1) → IdealMvPolynomialAevalEqZeroLinear U t →
  (∀ a b, aevalEqPolynomial b (τ a) = if a = b then 1 else 0) → K.RegAtEqnCondition (φ • dimInProof_4 τ) → K.EqnCondition_3 U κ →
  ValuationSubringIsDivisorial_2 Y c W → RegAtCondition_2 Y U h → RegAtCondition_2 W U j → (∃ i, h i ≠ 0) ∧ (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 →
    ∀ O : ValuationSubring V.K, IsDivisorial ℚ V.dim O → ArithmeticCondition_2 O t → ∃ (u : Fin V.dim → V.K) (i : Fin n),
      1 ≤ O.valuation ((κ / (φ * j l)) ^ c.den * h i ^ c.num * (Matrix.of fun a b => aevalEqPolynomial b (u a) / u a).det ^ c.den)

def IdealSheafDataSupportCondition : Prop := ∀ (k : Type) [Field k] (V : Variety k) (Y : V.X.IdealSheafData),
  (Y ≠ ⊥ → Y.support ≠ ⊤) ∧ ∀ U : V.X.affineOpens, ∃ (n : ℕ) (h : ℕ → V.K), (∀ i ≥ n, h i = 0) ∧
    ∀ m ≥ n, RegAtCondition_2 Y U fun i : Fin m => h i

def NumberFieldAffineOpensCondition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (Y : V.X.IdealSheafData)
  (l : V.LocalHeight) (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), AffineOpensEqnConditionCondition Y l →
  RegAtCondition_2 Y U h → IdealMvPolynomialAevalEqZeroLinear U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
    (P : V.Point F) (w : Place F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) →
      |l F P w + Real.log (⨆ i, w.norm (P.value (h i)))| ≤ Real.log (w.bound N')

def NumberFieldIdealSheafDataCondition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (Y : V.X.IdealSheafData),
  ∃ l, AffineOpensEqnConditionCondition Y l

def NumberFieldIdealSheafDataCondition_18 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (Y : V.X.IdealSheafData),
  IsStrictNormalCrossingsDivisor Y → DefsCondition Y 1

def NumberFieldIdealSheafDataCondition_11 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (Y : V.X.IdealSheafData)
  (r : ℕ), (∀ x ∈ Y.support, IsClosed ({x} : Set V.X) → ∃ z : Fin (r + 1) → V.X.presheaf.stalk x,
    IsPartOfParameters z ∧ ∀ i, algebraMap _ V.K (z i) ∈ affineOpensIdeal Y x) → DefsCondition Y (r + 1 : ℕ)

variable (G : ℕ → ℕ)

def PairAlgOfSizeCondition_3 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), AlgebraicIndependentAlgOfSize g P T → HeightBounds.ArithmeticEffectiveFormCondition P T → e ≤ g → (∀ j, AlgOfSize g (P.x ∘ T) (t j)) →
  (∀ i, AlgOfSize g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) → (∀ O : ValuationSubring P.K, IsDivisorial ℚ P.n O →
    ArithmeticCondition_2 O t → ∃ u i, 1 ≤ O.valuation (b i * P.matrixDet u ^ e)) →
  ∀ O : ValuationSubring P.K, ArithmeticCondition_2 O t → ∃ u i, (∀ l, AlgOfSize (G g) (P.x ∘ T) (u l)) ∧ P.matrixDet u ≠ 0 ∧
    1 ≤ O.valuation (b i * P.matrixDet u ^ e)

def PairAlgOfSizeCondition_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), AlgebraicIndependentAlgOfSize g P T → HeightBounds.ArithmeticEffectiveFormCondition P T → s ≤ g → n ≤ g → e ≤ g →
  (∀ j, AlgOfSize g (P.x ∘ T) (t j)) → (∀ i, AlgOfSize g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) →
  (∀ O : ValuationSubring P.K, IsDivisorial ℚ P.n O → ArithmeticCondition_2 O t →
    ∃ u i, 1 ≤ O.valuation (b i * P.matrixDet u ^ e)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F) (w : Place F), AlgOfSizeCondition (G g) (P.x ∘ T) z →
    (∀ j, w.norm (z.val (t j)) ≤ w.bound (factorial g)) → ∃ u i, (∀ l, AlgOfSize (G g) (P.x ∘ T) (u l)) ∧
      P.matrixDet u ≠ 0 ∧
        1 ≤ w.bound (factorial (G g)) * (w.norm (z.val (b i)) * w.norm (z.val (P.matrixDet u)) ^ e)

def GCondition_8 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_12 → CharZeroIntermediateFieldCondition_4.CharZeroValuationCondition → CharZeroValuationSubringCondition_24 → CharZeroMvPolynomialCondition_7
def LiftCondition_154 : Prop := AffineOpensValuationSubringCondition → RankDimCondition → NumberFieldCharZeroCondition → NumberFieldCharZeroCondition_5 → NumberFieldAffineOpensCondition_4
def ArithmeticCondition_33 : Prop := NumberFieldPlaceCondition → NumberFieldAdjoinCondition → AffineOpensOpensCondition → NumberFieldAffineOpensCondition
def LiftLiftConditionCondition : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CharZeroMvPolynomialCondition_7 → ∀ G G', Lift G G' →
  SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → IsAlgClosedValuationSubringCondition G → CharZeroIntermediateFieldCondition_4.IsAlgClosedValuationSubringCondition_2 G → PairAlgOfSizeCondition_3 G'
def LiftLiftConditionCondition_10 : Prop := NumberFieldPlaceCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → NumberFieldGermCondition G →
  PairAlgOfSizeCondition_3 G → PairAlgOfSizeCondition_2 G'
def LiftCondition_4 : Prop := NumberFieldPlaceCondition → NumberFieldDimCondition → RankDimCondition → NumberFieldCharZeroCondition → NumberFieldAffineOpensCondition_2 → NumberFieldAffineOpensCondition_4 →
  ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → PrimeWittVectorCondition G → NumberFieldPointCondition G → PairAlgOfSizeCondition_2 G → PairAlgOfSizeCondition G →
    NumberFieldGermCondition_2 G → (ArithmeticCondition_139 G → ArithmeticCondition_60 G') ∧ (ArithmeticCondition_187 G → ArithmeticCondition_186 G')
def ArithmeticConditionCondition_14 : Prop := NumberFieldPlaceCondition → NumberFieldEqnConditionCondition → NumberFieldCondition_9 → NumberFieldDimCondition → RankDimCondition → NumberFieldCharZeroCondition →
  NumberFieldAdjoinCondition → CompleteVarieties.NumberFieldAffineOpensCondition → ClosedsSupportIdentityCondition → IdealSheafDataSupportCondition → NumberFieldAffineOpensCondition → ∀ G₀, NumberFieldPointCondition G₀ →
    ∀ G, (ArithmeticCondition_60 G → NumberFieldIdealSheafDataCondition_3) ∧ (ArithmeticCondition_186 G → NumberFieldIdealSheafDataCondition_9)
def IsCMConditionCardConditionCondition : Prop := NumberFieldPlaceCondition → AffineOpensCondition → NumberFieldIdealSheafDataCondition_3 → NumberFieldIdealSheafDataCondition_5
def ArithmeticCondition_148 : Prop := NumberFieldPlaceCondition → NumberFieldEqnConditionCondition → NumberFieldAdjoinCondition → IdealSheafDataSupportCondition → NumberFieldIdealSheafDataCondition
def ArithmeticCondition_482 : Prop := IdealSheafDataIsStrictNormal → ArithmeticCondition_192 → AffineOpensCondition → RankDimCondition →
  NumberFieldAffineOpensCondition_3 → NumberFieldIdealSheafDataCondition_18
def ArithmeticCondition_445 : Prop := AffineOpensValuationSubringCondition_2 → NumberFieldIsClosedCondition → AffineOpensCondition → AffineOpensDimCondition →
  KaehlerDifferentialAlgebraMap → IsLocalRingDerivationCondition → RankDimCondition → IdealSheafDataSupportCondition → NumberFieldIdealSheafDataCondition_11

end Arithmetic.CompleteVarieties.IdealSheafHeights
