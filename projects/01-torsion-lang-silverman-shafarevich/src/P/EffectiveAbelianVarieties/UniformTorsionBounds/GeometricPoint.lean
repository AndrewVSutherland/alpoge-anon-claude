import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.IsRiemannForm
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.AbelianVariety

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj NumberField Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev Matrix2g (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R

section
variable {F : Type} [Field F] (i : F →+* Algebraic) (G H : Grp (Over (Spec (.of F))))

def HasEndRing (R : Type) [Ring R] : Prop := ∃ φ : R ≃ (G ⟶ G), ∀ a b,
  φ (a * b) = φ b ≫ φ a ∧ (φ (a + b)).hom.hom = (φ a).hom.hom * (φ b).hom.hom

variable {G H} in
def kernel (f : G ⟶ H) : Set (Over.mk (specMap i) ⟶ G.X) := {P | P ≫ f.hom.hom = 1}

def KernelBound (X : ℕ) : Prop := (∃ f : G ⟶ H, (kernel i f).Finite) → ∃ f : G ⟶ H, (kernel i f).encard ≤ X
end

variable {K : Ground} (X : ℕ) (A B : AbelianVariety K)

abbrev geometricGrp : Grp (Over (Spec (.of Algebraic))) := (Over.pullback (specMap (algebraMap K Algebraic))).mapGrp.obj A.toGrp

abbrev GeometricPoint : Type := A.Point (algebraMap K Algebraic)

variable {A} in
def arithmeticAction (s : Algebraic ≃ₐ[K] Algebraic) (P : GeometricPoint A) : GeometricPoint A :=
  (Over.homMk (specMap (s : Algebraic →+* Algebraic)) (by
    simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (specMap (algebraMap K Algebraic)) ⟶ Over.mk (specMap (algebraMap K Algebraic))) ≫ P

variable {A B} in
def IsHomOnTorsion (n : ℕ) (φ : GeometricPoint A → GeometricPoint B) : Prop := ∀ P Q, P ^ n = 1 → Q ^ n = 1 → φ (P * Q) = φ P * φ Q

def IsCM (x : Algebraic) : Prop := ∃ y, ∀ e : Algebraic →+* ℂ, e y = starRingEnd ℂ (e x)

def IsogenyKernelBound : Prop := KernelBound (algebraMap K Algebraic) A.toGrp B.toGrp X ∧ KernelBound (RingHom.id _) (geometricGrp A) (geometricGrp B) X

def FiniteLevelTate : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ n ≠ 0, ∀ φ : GeometricPoint A → GeometricPoint B, IsHomOnTorsion n φ →
  (∀ s P, P ^ n = 1 → φ (arithmeticAction s P) = arithmeticAction s (φ P)) →
    ∃ f : A.toGrp ⟶ B.toGrp, ∀ P : GeometricPoint A, P ^ n = 1 → P ≫ f.hom.hom = φ P ^ N

def StableSubgroupImage : Prop := ∀ n ≠ 0, ∀ H : Subgroup (GeometricPoint A), (∀ P ∈ H, P ^ n = 1 ∧ ∀ s, arithmeticAction s P ∈ H) →
  ∃ (N : ℕ) (u : A.toGrp ⟶ A.toGrp), 0 < N ∧ N ≤ X ∧ (∀ P : GeometricPoint A, P ^ n = 1 → P ≫ u.hom.hom ∈ H) ∧
    (∀ P ∈ H, ∃ Q : GeometricPoint A, Q ^ n = 1 ∧ Q ≫ u.hom.hom = P ^ N) ∧ (n.Prime → X < n → ∀ P ∈ H, P ≫ u.hom.hom = P)

def CommutantGaloisSpan : Prop := ∀ n ≠ 0, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : GeometricPoint A → GeometricPoint A, IsHomOnTorsion n φ →
  (∀ (u : A.toGrp ⟶ A.toGrp) (P : GeometricPoint A), P ^ n = 1 → φ (P ≫ u.hom.hom) = φ P ≫ u.hom.hom) →
    ∃ l : List (Algebraic ≃ₐ[K] Algebraic), ∀ P, P ^ n = 1 → φ P ^ N = (l.map (arithmeticAction · P)).prod

def TorsionCM : Prop :=
  {P : GeometricPoint A | IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM x → s x = x) → arithmeticAction s P = P}.encard ≤ X ∧
    {P : A.Point (RingHom.id K) | IsOfFinOrder P}.encard ≤ X

def PGroupImageBound : Prop := A.dimension ≠ 0 → ∀ l : ℕ, l.Prime →
  (∀ s : Algebraic ≃ₐ[K] Algebraic, (∀ ζ, IsOfFinOrder ζ → s ζ = ζ) →
    ∃ k, ∀ P : GeometricPoint A, P ^ l = 1 → arithmeticAction (s ^ l ^ k) P = P) → l ≤ X

def UniformEndRings : Prop := ∀ g d, ∃ S : Finset (Subring (Matrix2g g ℤ)), S.card ≤ bound g d ∧ (∀ R ∈ S, Order (bound g d) R) ∧
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.dimension = g →
    (∃ R ∈ S, HasEndRing (geometricGrp A) R) ∧ ∃ R ∈ S, HasEndRing A.toGrp R

def UniformPeriodData : Prop := ∀ g d, ∃ S : Finset (LieSubalgebra ℚ (Matrix2g g ℚ) × Matrix2g g ℤ), S.card ≤ bound g d ∧
  (∀ x ∈ S, Datum (bound g d) x) ∧
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.dimension = g → ∀ σ,
    (∃ Λ, A.IsPeriodLattice σ Λ) ∧ ∀ Λ, A.IsPeriodLattice σ Λ → ∃ P j E, IsPeriodBasis Λ P j ∧ IsRiemannForm j E ∧ (lieHull j, E) ∈ S

def UniformGaloisIsogenyBounds : Prop := ∀ g d (K : Ground) [NumberField K] (A B : AbelianVariety K), finrank ℚ K ≤ d → A.dimension ≤ g →
  B.dimension ≤ g → IsogenyKernelBound (bound g d) A B ∧ FiniteLevelTate (bound g d) A B ∧ StableSubgroupImage (bound g d) A ∧ CommutantGaloisSpan (bound g d) A ∧
    TorsionCM (bound g d) A ∧ PGroupImageBound (bound g d) A

def CMFieldProperties : Prop := (∀ ζ, IsOfFinOrder ζ → IsCM ζ) ∧ ∀ (F : Ground) [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, IsCM x

end TorsionPoints
