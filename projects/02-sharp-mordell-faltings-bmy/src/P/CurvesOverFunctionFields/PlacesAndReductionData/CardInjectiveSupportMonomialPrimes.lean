import P.CurvesOverFunctionFields.PlacesAndReductionData.Place

namespace Arithmetic.FunctionFieldCurves

open scoped Classical
open Polynomial

def EqnLocallyOpensToBaseData.sumMax {k F : Type} [Field k] [Field F] [Algebra k F] (D : EqnLocallyOpensToBaseData k F) : ℤ :=
  D.sum fun _ n => max 0 (-n)

def CommAlgebraMapNeTopData.toRingEquivRingEquiv {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] (σ : E ≃ₐ[F] E) : CommAlgebraMapNeTopData k E E where
  σ := σ.toRingEquiv
  τ := RingEquiv.refl k
  comm c := by
    simp only [AlgEquiv.coe_ringEquiv, RingEquiv.refl_apply]
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]

def IntermediateFieldAdjoinCondition_13 (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
    [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F']
    [IsScalarTower k F F'] : Prop :=
  IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ ∧
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
      (IsScalarTower.toAlgHom k F F'))

def PlaceValuationIdentityCondition_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (P : PlaceImpl k F) (a b : F), a ≠ 0 → b ≠ 0 → P.valuationIdentity (a * b) = P.valuationIdentity a + P.valuationIdentity b

def PlaceCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (P : PlaceImpl k F) (n : ℤ) (a b : F), P.oneLeFinrank n a → P.oneLeFinrank n b → P.oneLeFinrank n (a + b)

def PlaceValuationIdentityCondition_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (P : PlaceImpl k F) (c : k), c ≠ 0 → P.valuationIdentity (algebraMap k F c) = 0

def PlaceCondition_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (P : PlaceImpl k F) (a : F), a ∈ P.R ↔ P.oneLeFinrank 0 a

def PlaceValuationIdentityCondition_5 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (P : PlaceImpl k F), ∃ z : F, P.valuationIdentity z = 1

def PlaceAlgebraMapCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (P : PlaceImpl k F) (a : F), P.oneLeFinrank 0 a → P.oneLeFinrank 1 (a - algebraMap k F (P.val a))

def PlaceValuationIdentityCondition_6 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (a : F), a ≠ 0 → {P : PlaceImpl k F | P.valuationIdentity a ≠ 0}.Finite

def ArithmeticCondition_127 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (a : F), a ≠ 0 → (evalLePow k a).asIdealEqP = 0

def PlaceAlgebraMapCondition_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (a : F), (∀ P : PlaceImpl k F, P.oneLeFinrank 0 a) → ∃ c : k, a = algebraMap k F c

def InfinitePlaceCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F],
  Infinite (PlaceImpl k F)

def AlgebraMapFiniteDimensionalCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) →
    FiniteDimensional (IntermediateField.adjoin k {x}) F ∧
    (evalLePow k x).sumMax = (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def FrameCondition_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) → ∃ D : Derivation k F F, D x = 1

def DerivationCondition_4 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (D D' : Derivation k F F) (x : F), D x = 1 → D' = D' x • D

def FiniteDimensionalCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (E : EqnLocallyOpensToBaseData k F), FiniteDimensional k (pImpl k E)

def PlaceCondition_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (E : EqnLocallyOpensToBaseData k F) (f : F), f ∈ pImpl k E ↔ ∀ P : PlaceImpl k F, P.oneLeFinrank (-(E P)) f

def FrameFinrankCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F) (E : EqnLocallyOpensToBaseData k F),
    (Module.finrank k (pImpl k E) : ℤ) - Module.finrank k (pImpl k (Φ.K - E)) = E.asIdealEqP + 1 - genusImpl k F

def FrameGenusCondition_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F), Φ.K.asIdealEqP = 2 * (genusImpl k F : ℤ) - 2

def IsAlgClosedCharZeroCondition_16 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  IrreducibleSubmoduleCondition k (RatFunc k) ∧ genusImpl k (RatFunc k) = 0

def IsAlgClosedCharZeroCondition_18 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  (∀ P : PlaceImpl k (RatFunc k),
    (∃ a : k, P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∨ P.valuationIdentity RatFunc.X = -1) ∧
  (∀ a : k, ∃! P : PlaceImpl k (RatFunc k), P.valuationIdentity (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∧
  (∃! P : PlaceImpl k (RatFunc k), P.valuationIdentity RatFunc.X = -1)

def PlaceValuationIdentityCondition_7 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (P : PlaceImpl k F) (z : F), P.valuationIdentity z = 1 →
    ∃ φ : F →ₐ[k] LaurentSeries k, (∀ f, φ f = P.powerSeriesExpand z f) ∧
      φ z = HahnSeries.single (1 : ℤ) (1 : k)

def PlaceValuationIdentityCondition_9 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (P : PlaceImpl k F) (z f : F), P.valuationIdentity z = 1 → f ≠ 0 →
    (∀ i < P.valuationIdentity f, P.aevalEqZero_4 z i f = 0) ∧ P.aevalEqZero_4 z (P.valuationIdentity f) f ≠ 0

def PlaceValuationIdentityCondition_10 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (P : PlaceImpl k F) (z f g : F) (m N : ℤ) (c : ℤ → k), P.valuationIdentity z = 1 → P.oneLeFinrank 0 g → m ≤ N →
    f = (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g →
    (∀ i < m, P.aevalEqZero_4 z i f = 0) ∧ ∀ i ∈ Finset.Ico m N, P.aevalEqZero_4 z i f = c i

def PlaceDerivationCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (P : PlaceImpl k F) (z : F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    P.valuationIdentity z = 1 → (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ((∀ f ∈ P.R, a f ∈ P.R) ↔ a z ∈ P.R) ∧
    ∀ (f : F) (i : ℤ), P.aevalEqZero_4 z i (a f) = b (P.aevalEqZero_4 z i f) +
      ∑ j ∈ Finset.Icc (P.valuationIdentity (a z)) (i + 1 - P.valuationIdentity f),
        P.aevalEqZero_4 z j (a z) * ((i - j + 1 : ℤ) : k) * P.aevalEqZero_4 z (i - j + 1) f

def FramePlaceCondition_6 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F) (P : PlaceImpl k F) (z z' f : F), P.valuationIdentity z = 1 → P.valuationIdentity z' = 1 →
    P.aevalEqZero_4 z (-1) (f / Φ.D z) = P.aevalEqZero_4 z' (-1) (f / Φ.D z')

def FramePlaceCondition_7 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ Ψ : Frame k F) (P : PlaceImpl k F) (f : F), Φ.finrankBound P f = Ψ.finrankBound P (f * Ψ.D Φ.x)

def FramePlaceCondition_4 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F) (f : F), ∃ S : Finset (PlaceImpl k F),
    (∀ P ∉ S, Φ.finrankBound P f = 0) ∧ ∑ P ∈ S, Φ.finrankBound P f = 0

def FramePlaceCondition_8 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F) (P : PlaceImpl k F) (g : F), g ≠ 0 → Φ.finrankBound P (Φ.D g / g) = (P.valuationIdentity g : k)

def AddSubgroupRangeConditionCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F) (E : EqnLocallyOpensToBaseData k F) (S : Finset (PlaceImpl k F)) (h : PlaceImpl k F → F),
    (∃ f : F, (∀ P ∈ S, P.oneLeFinrank (-(E P)) (f - h P)) ∧ ∀ P ∉ S, P.oneLeFinrank (-(E P)) f) ↔
      ∀ q ∈ Φ.R 1 (-E), ∑ P ∈ S, Φ.finrankBound P (h P * q) = 0

def PlaceCondition_5 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (S : Finset (PlaceImpl k F)) (h : PlaceImpl k F → F) (n : PlaceImpl k F → ℤ),
    ∃ f : F, ∀ P ∈ S, P.oneLeFinrank (n P) (f - h P)

def PlaceCondition_6 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (S : Finset (PlaceImpl k F)) (Q : PlaceImpl k F) (h : PlaceImpl k F → F) (n : PlaceImpl k F → ℤ), Q ∉ S →
    ∃ f : F, (∀ P ∈ S, P.oneLeFinrank (n P) (f - h P)) ∧ ∀ P ∉ S, P ≠ Q → P.oneLeFinrank 0 f

def FiniteDimensionalPlaceCondition_2 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k E]
  (P : PlaceImpl k F), ∃ S : Finset (PlaceImpl k E), (∀ Q, Q.finitePlaceEqFinrank F = P ↔ Q ∈ S) ∧
    ∑ Q ∈ S, Q.hasDerivAtEqEta F = Module.finrank F E

def FiniteDimensionalPlaceCondition : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k E]
  (Q : PlaceImpl k E) (f : F), f ≠ 0 → Q.valuationIdentity (algebraMap F E f) = Q.hasDerivAtEqEta F * (Q.finitePlaceEqFinrank F).valuationIdentity f

def PairSpaceCondition_2 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k E],
  ∃ S : Finset (PlaceImpl k E), (∀ Q ∉ S, Q.hasDerivAtEqEta F = 1) ∧
    2 * (genusImpl k E : ℤ) - 2 = Module.finrank F E * (2 * (genusImpl k F : ℤ) - 2) +
      ∑ Q ∈ S, ((Q.hasDerivAtEqEta F : ℤ) - 1)

def FiniteDimensionalPlaceCondition_4 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k E]
  (P : PlaceImpl k F) (f : E), f ≠ 0 → ∃ S : Finset (PlaceImpl k E), (∀ Q, Q.finitePlaceEqFinrank F = P ↔ Q ∈ S) ∧
    P.valuationIdentity (Algebra.norm F f) = ∑ Q ∈ S, Q.valuationIdentity f

def FiniteDimensionalPlaceCondition_3 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F]
  [IrreducibleSubmoduleCondition k E] (P : PlaceImpl k F) (f : E), (∀ Q : PlaceImpl k E, Q.finitePlaceEqFinrank F = P → Q.oneLeFinrank 0 f) →
    ∃ S : Finset (PlaceImpl k E), (∀ Q, Q.finitePlaceEqFinrank F = P ↔ Q ∈ S) ∧
      (∀ i, P.oneLeFinrank 0 ((LinearMap.mulLeft F f).charpoly.coeff i)) ∧
      ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
          C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i =
        ∏ Q ∈ S, (X - C (Q.val f)) ^ Q.hasDerivAtEqEta F

def FiniteDimensionalIsGaloisCondition : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k E] (Q Q' : PlaceImpl k E), Q.finitePlaceEqFinrank F = Q'.finitePlaceEqFinrank F →
    ∃ σ : E ≃ₐ[F] E, Q.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ) = Q'

def AlgebraMapFieldRangeCondition : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [IrreducibleSubmoduleCondition k F] [IrreducibleSubmoduleCondition k E] (Q : PlaceImpl k E) (z : E), Q.valuationIdentity z = 1 →
    Nat.card {σ : E ≃ₐ[F] E // Q.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ) = Q} = Q.hasDerivAtEqEta F ∧
    ∀ σ τ : E ≃ₐ[F] E, Q.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv σ) = Q →
      Q.injectiveIdentity_2 (CommAlgebraMapNeTopData.toRingEquivRingEquiv τ) = Q → Q.val (σ z / z) = Q.val (τ z / z) → σ = τ

def AlgebraMapIntegralClosureCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (f g : F), (∀ c : k, f ≠ algebraMap k F c) →
    (g ∈ integralClosure (Algebra.adjoin k {f}) F ↔ ∀ P : PlaceImpl k F, P.oneLeFinrank 0 f → P.oneLeFinrank 0 g)

def EtaleCoordinatesFrameCurParData : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (A B : EqnLocallyOpensToBaseData k F) (s t u v : F), s ∈ pImpl k A → t ∈ pImpl k A → s ≠ 0 → t ≠ 0 →
    (∀ P : PlaceImpl k F, P.valuationIdentity s + A P = 0 ∨ P.valuationIdentity t + A P = 0) →
    u ∈ pImpl k B → v ∈ pImpl k B → s * u + t * v = 0 →
    ∃ w ∈ pImpl k (B - A), u = t * w ∧ v = -(s * w)

def FrameGenusCondition_5 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F) (n : ℤ), (n = 2 ∧ 3 ≤ genusImpl k F) ∨ (n = 3 ∧ 2 ≤ genusImpl k F) →
    IntermediateField.adjoin k {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'} = ⊤

def IsAlgClosedCondition_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (k' : Type) [Field k'] [Algebra k k'] [IsAlgClosed k'],
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : Algebra k' F') (_ : Algebra F F')
    (_ : IsScalarTower k k' F') (_ : IsScalarTower k F F'), IrreducibleSubmoduleCondition k' F' ∧ IntermediateFieldAdjoinCondition_13 k F k' F'

def IsDomainTensorProductCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F],
  IsDomain (TensorProduct k F F)

def StmtCondition (Stmt : ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'], Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'],
    IrreducibleSubmoduleCondition k F → IrreducibleSubmoduleCondition k' F' → IntermediateFieldAdjoinCondition_13 k F k' F' → Stmt k F k' F'

def StmtConditionGenusCondition : Prop := StmtCondition fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  genusImpl k' F' = genusImpl k F

def StmtConditionPlaceCondition : Prop := StmtCondition fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ P' : PlaceImpl k' F', (∃ P : PlaceImpl k F, P'.R.comap (algebraMap F F') = P.R ∧
      ∀ f : F, P'.valuationIdentity (algebraMap F F' f) = P.valuationIdentity f) ∨
    ∀ f : F, P'.oneLeFinrank 0 (algebraMap F F' f)) ∧
  ∀ P : PlaceImpl k F, ∃! P' : PlaceImpl k' F', P'.R.comap (algebraMap F F') = P.R

def StmtConditionPlaceCondition_2 : Prop := StmtCondition fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  ∀ (E : EqnLocallyOpensToBaseData k F) (E' : EqnLocallyOpensToBaseData k' F'),
    (∀ (P : PlaceImpl k F) (P' : PlaceImpl k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P) →
    (∀ P' : PlaceImpl k' F', (∀ P : PlaceImpl k F, P'.R.comap (algebraMap F F') ≠ P.R) → E' P' = 0) →
    Module.finrank k' (pImpl k' E') = Module.finrank k (pImpl k E)

def StmtConditionDerivationCondition : Prop := StmtCondition fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ D : Derivation k F F, ∃ D' : Derivation k' F' F',
      ∀ f, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
  ∀ (a : Derivation ℤ F F) (a' : Derivation ℤ k' k') (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    (∀ c : k, a' (algebraMap k k' c) = algebraMap k k' (b c)) →
    ∃ A : Derivation ℤ F' F', (∀ f, A (algebraMap F F' f) = algebraMap F F' (a f)) ∧
      ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c)

def PlaceInjectiveIdentityCondition : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [IrreducibleSubmoduleCondition k F] (φ : CommAlgebraMapNeTopData k F F') (P : PlaceImpl k F) (f : F),
    (P.injectiveIdentity_2 φ).valuationIdentity (φ.σ f) = P.valuationIdentity f ∧ (P.injectiveIdentity_2 φ).val (φ.σ f) = φ.τ (P.val f)

def GenusCondition_8 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [IrreducibleSubmoduleCondition k F], CommAlgebraMapNeTopData k F F' → IrreducibleSubmoduleCondition k F' ∧ genusImpl k F' = genusImpl k F


def FramePlaceCondition_2 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F) (P : PlaceImpl k F) (z : F), P.valuationIdentity z = 1 → Φ.K P = -P.valuationIdentity (Φ.D z)

def FiniteDimensionalCondition_2 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F],
  IrreducibleSubmoduleCondition k E

def IntermediateFieldFiniteDimensional_13 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (L : IntermediateField k F), L ≠ ⊥ → IrreducibleSubmoduleCondition k L ∧ FiniteDimensional L F

def FramePlaceCondition_3 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F) (P : PlaceImpl k F) (f g : F) (c : k),
    Φ.finrankBound P (f + g) = Φ.finrankBound P f + Φ.finrankBound P g ∧ Φ.finrankBound P (algebraMap k F c * f) = c * Φ.finrankBound P f

def FramePlaceCondition_9 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F) (P : PlaceImpl k F) (f : F), P.oneLeFinrank (-(Φ.K P)) f → Φ.finrankBound P f = 0

def FramePlaceCondition_5 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (Φ : Frame k F) (P : PlaceImpl k F) (z f : F), P.valuationIdentity z = 1 → P.oneLeFinrank (-(Φ.K P) - 1) f →
    Φ.finrankBound P f = P.val (f * z / Φ.D z)

def ArithmeticCondition_190 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (E : EqnLocallyOpensToBaseData k F), E.asIdealEqP < 0 → pImpl k E = ⊥

def GenusFinrankCondition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (E : EqnLocallyOpensToBaseData k F), 2 * (genusImpl k F : ℤ) - 2 < E.asIdealEqP →
    (Module.finrank k (pImpl k E) : ℤ) = E.asIdealEqP + 1 - genusImpl k F

def PlaceGenusCondition_6 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (E : EqnLocallyOpensToBaseData k F) (P : PlaceImpl k F), 2 * (genusImpl k F : ℤ) ≤ E.asIdealEqP →
    Module.finrank k (pImpl k (E - Finsupp.single P 1)) + 1 = Module.finrank k (pImpl k E)

def FinrankCondition_12 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (E : EqnLocallyOpensToBaseData k F), 0 ≤ E.asIdealEqP → (Module.finrank k (pImpl k E) : ℤ) ≤ E.asIdealEqP + 1

def PlaceGenusCondition_4 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (P Q : PlaceImpl k F), genusImpl k F = 0 → P ≠ Q →
    ∃ x : F, P.valuationIdentity x = 1 ∧ Q.valuationIdentity x = -1 ∧ (∀ R : PlaceImpl k F, R ≠ P → R ≠ Q → R.valuationIdentity x = 0) ∧
      IntermediateField.adjoin k {x} = ⊤

def PlaceValuationIdentityCondition_12 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
  (A B : EqnLocallyOpensToBaseData k F) (s t : F), s ∈ pImpl k A → t ∈ pImpl k A → s ≠ 0 → t ≠ 0 →
    (∀ P : PlaceImpl k F, P.valuationIdentity s + A P = 0 ∨ P.valuationIdentity t + A P = 0) →
    2 * (genusImpl k F : ℤ) - 2 < (B - A).asIdealEqP →
    ∀ f ∈ pImpl k (A + B), ∃ u ∈ pImpl k B, ∃ v ∈ pImpl k B, f = s * u + t * v

def FiniteDimensionalPlaceCondition_5 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IrreducibleSubmoduleCondition k F]
  [IrreducibleSubmoduleCondition k E] (D : EqnLocallyOpensToBaseData k F) (D' : EqnLocallyOpensToBaseData k E),
    (∀ Q : PlaceImpl k E, D' Q = (Q.hasDerivAtEqEta F : ℤ) * D (Q.finitePlaceEqFinrank F)) →
    ∀ f : F, algebraMap F E f ∈ pImpl k D' ↔ f ∈ pImpl k D

def CharZeroIsAlgebraicCondition_3 : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L]
  [Algebra.IsAlgebraic K L] (a : Derivation ℤ K K),
    ∃! A : Derivation ℤ L L, ∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)

def TranscendentalIntermediateField : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (x : L),
  Transcendental K x → IntermediateField.adjoin K {x} = ⊤ →
    ∀ (a : Derivation ℤ K K) (y : L), ∃ A : Derivation ℤ L L,
      (∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)) ∧ A x = y

structure CardInjectiveSupportMonomialPrimes : Prop where
  unfoldVAdd : PlaceValuationIdentityCondition_2
  addValuationWithTop : PlaceCondition
  ratFunc : PlaceValuationIdentityCondition_3
  placeCondition_2 : PlaceCondition_3
  ratFunc_3 : PlaceValuationIdentityCondition_5
  ratFunc_2 : PlaceAlgebraMapCondition
  ratFunc_4 : PlaceValuationIdentityCondition_6
  arithmeticCondition_2 : ArithmeticCondition_127
  ratFunc_15 : PlaceAlgebraMapCondition_2
  ratFunc_8 : InfinitePlaceCondition
  sumMax : AlgebraMapFiniteDimensionalCondition
  frameCondition : FrameCondition_3
  derivationCondition : DerivationCondition_4
  ratFunc_5 : FiniteDimensionalCondition
  placeCondition : PlaceCondition_2
  saturationInProof : FrameFinrankCondition
  ratFunc_7 : FrameGenusCondition_3
  ratFunc_50 : IsAlgClosedCharZeroCondition_16
  ratFunc_40 : IsAlgClosedCharZeroCondition_18
  ratFunc_30 : PlaceValuationIdentityCondition_7
  ratFunc_17 : PlaceValuationIdentityCondition_9
  ratFunc_21 : PlaceValuationIdentityCondition_10
  ratFunc_11 : PlaceDerivationCondition
  ratFunc_43 : FramePlaceCondition_6
  ratFunc_58 : FramePlaceCondition_7
  ratFunc_25 : FramePlaceCondition_4
  ratFunc_27 : FramePlaceCondition_8
  dualInProof_7 : AddSubgroupRangeConditionCondition
  placeCondition_5 : PlaceCondition_5
  placeCondition_3 : PlaceCondition_6
  ratFunc_26 : FiniteDimensionalPlaceCondition_2
  ratFunc_28 : FiniteDimensionalPlaceCondition
  comapDistinctLeAevalIdentity : PairSpaceCondition_2
  ratFunc_42 : FiniteDimensionalPlaceCondition_4
  ratFunc_35 : FiniteDimensionalPlaceCondition_3
  ratFunc_54 : FiniteDimensionalIsGaloisCondition
  inertia : AlgebraMapFieldRangeCondition
  ratFunc_47 : AlgebraMapIntegralClosureCondition
  adjoinIdentity : EtaleCoordinatesFrameCurParData
  ratFunc_37 : FrameGenusCondition_5
  ratFunc_36 : IsAlgClosedCondition_3
  arithmeticInProof_98 : IsDomainTensorProductCondition
  ratFunc_49 : StmtConditionGenusCondition
  ratFunc_44 : StmtConditionPlaceCondition
  ratFunc_55 : StmtConditionPlaceCondition_2
  ratFunc_45 : StmtConditionDerivationCondition
  ratFunc_12 : PlaceInjectiveIdentityCondition
  genusCondition : GenusCondition_8
  ratFunc_9 : FramePlaceCondition_2
  ratFunc_31 : FiniteDimensionalCondition_2
  ratFunc_19 : IntermediateFieldFiniteDimensional_13
  ratFunc_13 : FramePlaceCondition_3
  ratFunc_16 : FramePlaceCondition_9
  ratFunc_18 : FramePlaceCondition_5
  arithmeticCondition_5 : ArithmeticCondition_190
  ratFunc_10 : GenusFinrankCondition
  ratFunc_14 : PlaceGenusCondition_6
  finrankCondition : FinrankCondition_12
  ratFunc_48 : PlaceGenusCondition_4
  ratFunc_56 : PlaceValuationIdentityCondition_12
  ratFunc_63 : FiniteDimensionalPlaceCondition_5
  ratFunc_20 : CharZeroIsAlgebraicCondition_3
  ratFunc_38 : TranscendentalIntermediateField

end Arithmetic.FunctionFieldCurves
