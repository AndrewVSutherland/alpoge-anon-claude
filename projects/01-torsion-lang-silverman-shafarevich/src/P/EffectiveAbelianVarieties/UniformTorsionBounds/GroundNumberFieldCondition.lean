import P.EffectiveAbelianVarieties.UniformTorsionBounds.GeometricPoint

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open scoped MatrixGroups
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K : Ground} (X : ℕ) (A B : AbelianVariety K)

def WittVectorData : Prop := ∃ l : List (AbelianVariety K), l.length ≤ X ∧ ∀ B : AbelianVariety K, B.dimension = A.dimension →
  (∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K Algebraic) f).Finite) → ∃ C ∈ l, Nonempty (B.toGrp ≅ C.toGrp)

def NumberFieldMvPolynomialCondition_6 : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ f : A.toGrp ⟶ B.toGrp, kernel (algebraMap K Algebraic) f ⊆ {1} →
  ∃ f' : B.toGrp ⟶ A.toGrp, (f ≫ f').hom.hom = 𝟙 A.X ^ N

def ArithmeticActionToGrpCondition : Prop := ∀ n, X < n → ∀ φ : GeometricPoint A → GeometricPoint B, IsHomOnTorsion n φ →
  (∀ s P, P ^ n = 1 → φ (arithmeticAction s P) = arithmeticAction s (φ P)) → (∀ P, P ^ n = 1 → φ P = 1 → P = 1) →
    ∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K Algebraic) f).Finite

section
variable {A} {σ : K →+* ℂ} (u : (Fin A.dimension → ℂ) →+ Additive (A.Point σ))
def AbelianVarietyToOverOpensToOverData : Prop := ∃ (U : _) (t : Fin A.dimension → Γ(A.X.left, U)), Function.Surjective u ∧
  (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => value (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
  ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => value (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

theorem additiveIff (Λ) : A.IsPeriodLattice σ Λ ↔
    ∃ u : _ →+ Additive (A.Point σ), u.ker = Λ ∧ AbelianVarietyToOverOpensToOverData u :=
  ⟨fun ⟨u, U, t, a, b⟩ => ⟨u, a, U, t, b⟩, fun ⟨u, a, U, t, b⟩ => ⟨u, U, t, a, b⟩⟩

def ToMulSpecMapCondition {I : Type} [Fintype I] (P : Matrix (Fin A.dimension) I ℂ) (E : Matrix I I ℤ) : Prop :=
  ∀ τ : ℂ ≃+* ℂ, (∀ x, τ (σ x) = σ x) → ∀ n : ℕ, n ≠ 0 → ∀ m q : Fin 2 → I → ℤ,
    (∀ k, (u (P *ᵥ fun i => q k i / n)).toMul.left = specMap (τ : ℂ →+* ℂ) ≫ (u (P *ᵥ fun i => m k i / n)).toMul.left) →
      τ (Complex.exp (2 * Real.pi * Complex.I * ((m 0 ⬝ᵥ E *ᵥ m 1 : ℤ) / n))) =
        Complex.exp (2 * Real.pi * Complex.I * ((q 0 ⬝ᵥ E *ᵥ q 1 : ℤ) / n))
end

def AdditivePointCondition_2 : Prop := ∀ σ (u : _ →+ Additive (A.Point σ)), AbelianVarietyToOverOpensToOverData u →
  ∃ (P : _) (j : Matrix2g A.dimension ℝ) (E : _), IsPeriodBasis u.ker P j ∧ IsRiemannForm j E ∧ E.det ≤ X ∧ ToMulSpecMapCondition u P E

def GroundNumberFieldCondition_2 : Prop := ∀ g d (K : Ground) [NumberField K] (A B : AbelianVariety K), finrank ℚ K ≤ d → A.dimension ≤ g →
  B.dimension ≤ g → WittVectorData (bound g d) A ∧ NumberFieldMvPolynomialCondition_6 (bound g d) A B ∧ ArithmeticActionToGrpCondition (bound g d) A B ∧
    AdditivePointCondition_2 (bound g d) A

def SubalgebraCardCondition_2 : Prop := ∀ g d, ∃ S : Finset (Matrix2g g ℝ), S.card ≤ bound g d ∧
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.dimension = g → ∀ σ Λ P (j : Matrix2g g ℝ),
    A.IsPeriodLattice σ Λ → IsPeriodBasis Λ P j → IsLieAbelian (lieHull j) → ∃ P', ∃ j' ∈ S, IsPeriodBasis Λ P' j'

variable {A} in
def ArithmeticActionOfAddCondition {n : ℕ} (e : Multiplicative (Fin 2 → ZMod n) →* GeometricPoint A) (s : Algebraic ≃ₐ[K] Algebraic)
    (a : Matrix (Fin 2) (Fin 2) (ZMod n)) : Prop := ∀ v, arithmeticAction s (e (ofAdd v)) = e (ofAdd (a *ᵥ v))

def MultiplicativeZModCondition : Prop := ∃ M, 0 < M ∧ M ≤ X ∧ ∀ n ≠ 0, ∀ e : Multiplicative (Fin 2 → ZMod n) →* GeometricPoint A, Function.Injective e →
  (∀ a : SL(2, ZMod n), (∃ Y : Matrix (Fin 2) (Fin 2) (ZMod n), a.1 = 1 + M • Y) → ∃ s ∈ commutator _, ArithmeticActionOfAddCondition e s a.1) ∧
    Nat.card (GL (Fin 2) (ZMod n)) ≤ X * Nat.card {a : GL (Fin 2) (ZMod n) | ∃ s, ArithmeticActionOfAddCondition e s a.1}

def GroundNumberFieldCondition_7 : Prop := ∀ d (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.dimension = 1 →
  HasEndRing (geometricGrp A) ℤ → MultiplicativeZModCondition (bound 1 d) A

end TorsionPoints
