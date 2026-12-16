module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition
public import P.VarietiesOverNumberFields.RegularFunctions.AbcStatementPairConditionCondition
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing TopologicalSpace Arithmetic.V.SchemeSetting Variety

def NumberFieldEqnConditionCondition_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s)
  (D : V.Divisor) (f : Fin (q + 1) → V.K) (l : V.LocalHeight), (∀ i, D.EqnCondition_3 (𝒜.U i) (f i)) →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F),
    ∃ i, 𝒜.IsMaxOrderIndexSet P w i ∧ l F P w = -Real.log (w.norm (P.value (f i)))) → D.IsWeilFunction l

def NumberFieldIdealSheafDataCondition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (D : V.Divisor),
  ∃ l, D.IsWeilFunction l

def ArithmeticCondition_192 : Prop := ∀ (k : Type) [Field k] (V : Variety k),
  (∀ ω, ω ≠ 0 → ∃ K : V.Divisor, K.RegAtEqnCondition ω) ∧ ∃ K : V.Divisor, K.IsHomogeneousEvalCondition

def MatrixSiegelCondition_83 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (ι : Type) [Fintype ι]
  (D : ι → V.Divisor) (l : ι → V.LocalHeight) (n : ι → ℤ) (f : V.K), (∀ i, (D i).IsWeilFunction (l i)) → f ≠ 0 →
  (∀ x, RegAt x (f * ∏ i, (D i).eqn x ^ n i)) → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F), P.pt ∉ Z →
      Real.log (w.norm (P.value f)) ≤ ∑ i, n i * l i F P w + Real.log (w.bound N)

def NumberFieldEqnCondition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (A : V.Divisor)
  (l : V.LocalHeight) (M : ℕ) (σ : Fin M → V.K), A.IsWeilFunction l → (∀ i, A.WittVectorMvPolynomialCondition 1 (σ i)) →
  (∀ x, ∃ i, IsUnitAt x (σ i * A.eqn x)) → ∃ (Z : Closeds V.X) (N : ℕ+) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Z →
      (∀ w, |l F P w - Real.log (⨆ i, w.norm (P.value (σ i)))| ≤ Real.log (w.bound N)) ∧
        |l.height P - Height.logHeight (P.value ∘ σ) / finrank k F| ≤ C

def NumberFieldDimCondition_13 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (A : V.Divisor) (m : ℕ)
  (σ : Fin (V.dim + 1) → V.K), A.AlgebraicIndependentDimCondition m σ → A.AtTopDimCondition

def IsRegularLocalRingAdicCompletion : Prop := ∀ (A : Type) [CommRing A] [IsRegularLocalRing A] (h : A) (n : ℕ)
  (y : Fin n → AdicCompletion (maximalIdeal A) A) (J : Finset (Fin n)), (n : WithBot ℕ∞) = ringKrullDim A →
  Ideal.span (Set.range y) = maximalIdeal _ → Associated (algebraMap A _ h) (∏ i ∈ J, y i) → HasNormalCrossings h

def SchemeEtaleCondition : Prop := ∀ (k : Type) [Field k] (V : Variety k) (D : V.Divisor) (Y : Scheme.{0}) (π : Y ⟶ V.X)
  [Etale π] (I : Y.IdealSheafData), Function.Surjective π → IsStrictNormalCrossingsDivisor I →
  (∀ y : Y, ∃ (h : V.X.presheaf.stalk (π y)) (W : Y.affineOpens) (hy : y ∈ W.1), algebraMap _ V.K h = D.eqn (π y) ∧
    (I.ideal W).map (Y.presheaf.germ W.1 y hy).hom = Ideal.span {π.stalkMap y h}) → D.IsClosedPresheafCondition

def AffineOpensValuationSubringCondition : Prop := ∀ (k : Type) [Field k] (V : Variety k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, RegAt x f) → f ∈ O) →
    ∃ x ∈ U.1, DominatesImpl O (algebraMap (V.X.presheaf.stalk x) V.K)

def ValuationSubringDominatesCondition : Prop := ∀ (k : Type) [Field k] (V : Variety k) (O : ValuationSubring V.K) (x y : V.X),
  DominatesImpl O (algebraMap (V.X.presheaf.stalk x) V.K) → DominatesImpl O (algebraMap (V.X.presheaf.stalk y) V.K) → x = y

def ArithmeticConditionCondition_92 : Prop := NumberFieldPlaceCondition → NumberFieldAdjoinCondition → AffineOpensValuationSubringCondition → ValuationSubringDominatesCondition → NumberFieldEqnConditionCondition_2
def ArithmeticCondition_148 : Prop := NumberFieldEqnConditionCondition → NumberFieldEqnConditionCondition_2 → NumberFieldIdealSheafDataCondition
def ArithmeticConditionCondition_82 : Prop := AffineOpensCondition → IsDomainIsFractionRingCondition → AffineOpensDimCondition → RankDimCondition →
  KaehlerDifferentialAlgebraMap → ArithmeticCondition_192
def ArithmeticCondition_531 : Prop := NumberFieldPlaceCondition → NumberFieldEqnConditionCondition → NumberFieldDimCondition → NumberFieldAdjoinCondition → NumberFieldAffineOpensCondition →
  ClosedsSupportIdentityCondition → ∀ G, NumberFieldPointCondition G → MatrixSiegelCondition_83
def ArithmeticCondition_346 : Prop := NumberFieldPlaceCondition → NumberFieldEqnConditionCondition → NumberFieldDimCondition → NumberFieldAdjoinCondition → NumberFieldAffineOpensCondition →
  ClosedsSupportIdentityCondition → ∀ G, NumberFieldPointCondition G → NumberFieldEqnCondition
def ArithmeticCondition_544 : Prop := CharZeroIsTranscendenceBasis_5 → NumberFieldEqnConditionCondition → NumberFieldDimCondition → ValuationSubringAlgebraMapCondition_7 → NumberFieldDimCondition_13

end Arithmetic.CompleteVarieties
