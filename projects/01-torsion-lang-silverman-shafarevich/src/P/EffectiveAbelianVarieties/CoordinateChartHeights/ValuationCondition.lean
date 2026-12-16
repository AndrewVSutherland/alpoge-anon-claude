import P.EffectiveAbelianVarieties.CoordinateChartHeights.Isomorphic

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory AlgebraicGeometry CategoryTheory NumberField Height

structure MatrixLinearIndependentCondition {K : Type} [Field K] (X : Over (Spec (.of K))) (ι : Type) where
  domain : ι → X.left.Opens
  ratio : ∀ j, ι → Γ(X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  matrixIdentityEqOne : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → ev P (domain j) (ratio j k) = ev P (domain j) (ratio j i) * ev P (domain i) (ratio i k)
  generate : ∀ j (s : Γ(X.left, domain j)), ∃ p : MvPolynomial ι K, ∀ (R : Type) [CommRing R]
    (e : K →+* R) (P : spec e ⟶ X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      ev P.left (domain j) s = p.eval₂ e fun i => ev P.left (domain j) (ratio j i)

def MatrixLinearIndependentCondition.AevalIdentityCondition {K : Type} [Field K] {X : Over (Spec (.of K))} {ι : Type} (c : MatrixLinearIndependentCondition X ι) {R : Type}
    [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι → R) : Prop :=
  ∃ j, ⊤ ≤ P ⁻¹ᵁ c.domain j ∧ IsUnit (x j) ∧ ∀ i, x i = x j * ev P (c.domain j) (c.ratio j i)

def LogHeightFoldrCondition (H : ℕ) (R : List (List ℤ)) {K : Type} [Field K] [NumberField K] (x : K) : Prop :=
  logHeight₁ x ≤ H ∧ ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧ l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0

def XIdentityAlgebraicNumbersCondition (H : ℕ) {K : snocLast} (p : K → Prop) (A : OverSpecGrpGaloisData K) : Prop :=
  ∃ m ≤ H, ∃ d ≤ H, ∃ (c : MatrixLinearIndependentCondition A.X (Fin m)) (o : Fin m → K) (S : Set ((Fin d → Fin m) → K)),
    c.AevalIdentityCondition (0 : MatrixMvPolynomialMatrixZeroLocus A).xIdentity_2 (fun i => o i) ∧ (∀ i, p (o i)) ∧ (∀ Q ∈ S, ∀ μ, p (Q μ)) ∧
      ∀ y : Fin m → AlgebraicNumbers, (∃ P : MatrixMvPolynomialMatrixZeroLocus A, c.AevalIdentityCondition P.xIdentity_2 y) ↔
        y ≠ 0 ∧ ∀ Q ∈ S, ∑ μ, (Q μ : AlgebraicNumbers) * ∏ j, y (μ j) = 0

def ComputableNumberFieldCondition_11 (β : ℕ → ℕ) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K), Module.finrank ℚ K ≤ β n → dim A ≤ β n →
    Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → (∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), n < E.p → MvPolynomialSubtypeCondition A w) →
      XIdentityAlgebraicNumbersCondition (H n) (LogHeightFoldrCondition (H n) (R n)) A

def AlgebraicNumbersXIdentityCondition : Prop := ∀ (K : snocLast) (A B : OverSpecGrpGaloisData K) (ι : Type) (c : MatrixLinearIndependentCondition A.X ι) (c' : MatrixLinearIndependentCondition B.X ι) (o : ι → AlgebraicNumbers),
  (∀ y : ι → AlgebraicNumbers, (∃ P : MatrixMvPolynomialMatrixZeroLocus A, c.AevalIdentityCondition P.xIdentity_2 y) ↔ ∃ Q : MatrixMvPolynomialMatrixZeroLocus B, c'.AevalIdentityCondition Q.xIdentity_2 y) →
    c.AevalIdentityCondition (0 : MatrixMvPolynomialMatrixZeroLocus A).xIdentity_2 o → c'.AevalIdentityCondition (0 : MatrixMvPolynomialMatrixZeroLocus B).xIdentity_2 o → IsomorphicImpl A B

def ValuationCondition_32 : Prop :=
  (IsWeightedHomogeneousLogHeightTheory.valuationInProof → ∀ b, ComputableNumberFieldCondition_11 fun _ => b) ∧ (IsWeightedHomogeneousLogHeightTheory.ComputableCondition → ComputableNumberFieldCondition_11 id) ∧ AlgebraicNumbersXIdentityCondition

end ExplicitAbelianVarieties
