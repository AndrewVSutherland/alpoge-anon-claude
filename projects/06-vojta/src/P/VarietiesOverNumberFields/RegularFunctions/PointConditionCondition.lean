module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace Arithmetic.V.SchemeSetting Variety

abbrev toBaseDim_2 {k : Type} [Field k] (V : SchemeToBaseSpecToBaseData k) : Variety k where
  X := V.X
  toBase := V.toBase
  dim := V.dim
  algebraMap_eq := V.algebraMap_eq

def AffineOpensIdealCondition {k : Type} [Field k] {V : Variety k} (D' : V.Divisor) (D : V.X.IdealSheafData) : Prop :=
  ∀ (U : V.X.affineOpens) (h : Γ(V.X, U.1)) (x : V.X) (hx : x ∈ U.1), D.ideal U = Ideal.span {h} →
    IsUnitAt x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx h) / D'.eqn x)

def EqnConditionChartCondition {k : Type} [Field k] (V : SchemeToBaseSpecToBaseData k) (A : (toBaseDim_2 V).Divisor) : Prop :=
  ∀ b, A.EqnCondition_3 (V.chartImpl b) (V.coord 0 / V.coord b)

def IdealSheafDataIsStrictNormal : Prop := ∀ (k : Type) [Field k] (V : Variety k) (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D →
  ∃ D' : V.Divisor, AffineOpensIdealCondition D' D ∧ D'.IsClosedPresheafCondition ∧ D'.supportIdentity_2 = D.support

def NumberFieldCondition_41 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k),
  ∃ A, EqnConditionChartCondition V A ∧ A.AtTopDimCondition

def PointCondition_4 : Prop := ∀ (k : Type) [Field k] (V : SchemeToBaseSpecToBaseData k) (F : Type) [Field F]
  [Algebra k F] (P : V.PointImpl F), ∃ P' : (toBaseDim_2 V).Point F, P'.pt = P.pt ∧
    ∀ (ι E : Type) [AddCommGroup E] [Module V.K E] (e : E) (f : ι → V.K) (z : ι → F), e ≠ 0 →
      (∀ i, f i = 0 ∨ IsUnitAt (V := toBaseDim_2 V) P.pt (f i)) →
      SchemeToBaseSpecToBaseData.PresheafStalkCondition P (fun i => f i • e) z → ∃ c : F, c ≠ 0 ∧ z = c • (P'.value ∘ f)

def IdealSheafDataDimCondition : Prop := ∀ (k : Type) [Field k] (V : SchemeToBaseSpecToBaseData k) (D : V.X.IdealSheafData)
  (K D' A : (toBaseDim_2 V).Divisor) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (a : ℕ) (f : V.K), K.RegAtEqnCondition ω →
  AffineOpensIdealCondition D' D → EqnConditionChartCondition V A → V.ChartAffineOpensCondition D a (f • ω) →
    ∀ x, RegAt x (f * (K.eqn x * D'.eqn x * A.eqn x ^ a))

def NumberFieldIdealSheafDataCondition_20 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
  (D : V.X.IdealSheafData) (D' : (toBaseDim_2 V).Divisor) (l : (toBaseDim_2 V).LocalHeight), IsStrictNormalCrossingsDivisor D →
  AffineOpensIdealCondition D' D → D'.IsWeilFunction l → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (toBaseDim_2 V).Point F) (c : F), P.pt ∉ Z → c ≠ 0 →
      {w | V.ValuationAevalCondition_2 D (c • fun i => P.value (V.coord i / V.coord 0)) w}.Finite ∧ ∀ w : FinitePlace F,
        ¬ V.ValuationAevalCondition_2 D (c • fun i => P.value (V.coord i / V.coord 0)) w.maximalIdeal →
          l F P (.inr w) ≤ Real.log (Place.bound (.inr w) N)

def PointConditionCondition_15 : Prop := SchemeEtaleCondition → IdealSheafDataIsStrictNormal
def PointConditionCondition_14 : Prop := IsDomainIsFractionRingCondition → NumberFieldEqnConditionCondition → NumberFieldDimCondition → NumberFieldDimCondition_13 → NumberFieldCondition_41
def PointConditionCondition_10 : Prop := NumberFieldPlaceCondition → NumberFieldIdealSheafDataCondition_10 → NumberFieldIdealSheafDataCondition → NumberFieldCondition_41 → MatrixSiegelCondition_83 →
  NumberFieldEqnCondition → ClosedsSupportIdentityCondition → NumberFieldIdealSheafDataCondition_20
def PointConditionCondition_7 : Prop := NumberFieldPlaceCondition → NumberFieldIdealSheafDataCondition → NumberFieldPointCondition_4 → ArithmeticCondition_192 → MatrixSiegelCondition_83 → NumberFieldEqnCondition →
  ClosedsSupportIdentityCondition → RankDimCondition → IdealSheafDataIsStrictNormal → NumberFieldCondition_41 → PointCondition_4 → IdealSheafDataDimCondition →
    NumberFieldIdealSheafDataCondition_20 → NumberFieldClosedsCondition → NumberFieldIdealSheafDataCondition_2

end Arithmetic.CompleteVarieties
