import P.EffectiveAbelianVarieties.UniformTorsionBounds.GeometricPoint
import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open SiegelModularVarieties (idealMvPowerSeries_2)
open SiegelModularVarieties.MumfordTateBounds (snocLast)
open Fintype (card)

abbrev differentiableAtDeriv (F : Type) [Field F] := Grp (CategoryTheory.Over (Spec (.of F)))
abbrev MvPolynomialAevalCondition {F : Type} [Field F] (i : F →+* Algebraic) (G : differentiableAtDeriv F) : Type := CategoryTheory.Over.mk (specMap i) ⟶ G.X
abbrev matrixInProof_55 (α C : Type) [Group C] : Type := ∀ n : ℕ+, Multiplicative (α → ZMod n) →* C
abbrev DualCondition (K : Ground) : Type := Algebraic ≃ₐ[K] Algebraic
def InjectiveRangeCondition_2 {α C : Type} [Group C] (t : matrixInProof_55 α C) : Prop :=
  ∀ n, Function.Injective (t n) ∧ ∀ P, P ∈ (t n).range ↔ P ^ (n : ℕ) = 1

section
variable {F α κ : Type} [Field F] {i : F →+* Algebraic} {G H : differentiableAtDeriv F} [Fintype α] [DecidableEq α] [Fintype κ]
  (t : matrixInProof_55 α (MvPolynomialAevalCondition i G)) (t' : matrixInProof_55 κ (MvPolynomialAevalCondition i H))
def PrimrecConstCondition (f : G ⟶ H) (a : Matrix κ α ℤ) : Prop :=
  ∀ n p, t n (ofAdd p) ≫ f.hom.hom = t' n (ofAdd (adjoinEqA (ZMod n) a *ᵥ p))
structure Dual (U : AddSubgroup (Matrix κ α ℤ)) : Prop where
  mat : ∀ f, ∃ a ∈ U, PrimrecConstCondition t t' f a ∧ ∀ δ, IsHomogeneousEvalCondition_4 a δ → ∀ P ∈ kernel i f, P ^ δ = 1
  mor : ∀ a ∈ U, ∃ f, PrimrecConstCondition t t' f a
  ext : ∀ f f' a, PrimrecConstCondition t t' f a → PrimrecConstCondition t t' f' a → f = f'
  add : ∀ f f' : G ⟶ H, ∃ f'' : G ⟶ H, f''.hom.hom = f.hom.hom * f'.hom.hom
end

variable {K : Ground}
structure frameInProof (A : AbelianVariety K) (g : ℕ) where
  L : EvenAevalIdentityValuationData (DualCondition K) (idealMvPowerSeries_2 g)
  t : matrixInProof_55 (idealMvPowerSeries_2 g) (GeometricPoint A)
  mulEqIsOfFinOrder : InjectiveRangeCondition_2 t
  law : ∀ s n p, arithmeticAction s (t n (ofAdd p)) = t n (ofAdd (fractionRingAlgebraMap n (L.ρ s) *ᵥ p))
variable {A : AbelianVariety K} {g : ℕ}
def LimitsPullbackCondition (u : GeometricPoint A ≃* MvPolynomialAevalCondition (RingHom.id _) (geometricGrp A)) : Prop := ∀ P, (u P).left ≫ Limits.pullback.fst _ _ = P.left
def frameInProof.up (Φ : frameInProof A g) (u : GeometricPoint A ≃* MvPolynomialAevalCondition (RingHom.id _) (geometricGrp A)) : matrixInProof_55 (idealMvPowerSeries_2 g) (MvPolynomialAevalCondition (RingHom.id _) (geometricGrp A)) :=
  fun n => u.toMonoidHom.comp (Φ.t n)
def MeasureSubgroupEquivCondition (e : Algebraic →+* ℂ) {k : snocLast} (r : subgroupRingAut k →* DualCondition K) : Prop := ∀ σ x, e (r σ x) = σ.1 (e x)
def elimInr (P : ∀ {K : Ground} [NumberField K], AbelianVariety K → AbelianVariety K → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A B : AbelianVariety K), P A B

def LieFinrankCondition : Prop := elimInr fun A _ => ∃ u, LimitsPullbackCondition (A := A) u
def MvPolynomialExpCondition : Prop := ∀ (K : Ground) (e : Algebraic →+* ℂ) (k : snocLast), (∀ x : K, e x ∈ k) → ∃ r : subgroupRingAut k →* DualCondition K, MeasureSubgroupEquivCondition e r
def AlgebraicMatrixCondition_2 : Prop := ∀ (F α : Type) [Field F] [Fintype α] [DecidableEq α] (i : F →+* Algebraic) (G : differentiableAtDeriv F) (t : matrixInProof_55 α (MvPolynomialAevalCondition i G))
  U (v : GL α ℤ) (O : Subring (Matrix α α ℤ)), InjectiveRangeCondition_2 t → Dual t t U → (∀ a, a ∈ O ↔ v.1 * a * v⁻¹.1 ∈ U) → HasEndRing G O
def AlgebraicMatrixCondition : Prop := ∀ (F α κ : Type) [Field F] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ] (i : F →+* Algebraic)
  (G H : differentiableAtDeriv F) (t : matrixInProof_55 α (MvPolynomialAevalCondition i G)) (t' : matrixInProof_55 κ (MvPolynomialAevalCondition i H)) U X Y, InjectiveRangeCondition_2 t → InjectiveRangeCondition_2 t' → Dual t t' U → X ^ card α ≤ Y →
    ((∃ a ∈ U, ∃ δ, IsHomogeneousEvalCondition_4 a δ) → ∃ a ∈ U, ∃ δ ≤ X, IsHomogeneousEvalCondition_4 a δ) → KernelBound i G H Y
def ElimInrFrameCondition_2 : Prop := elimInr fun A B => ∀ g g' (Φ : frameInProof A g) (Φ' : frameInProof B g') X,
  (Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤) → MatrixZModCondition_4 Φ.L Φ'.L X → FiniteLevelTate X A B) ∧
    (Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → ZXCondition Φ.L X → CommutantGaloisSpan X A)
def ElimInrFrameCondition_7 : Prop := elimInr fun A _ => ∀ g (Φ : frameInProof A g) X,
  Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤) → Sub Φ.L X → IsPrimitiveRootCondition Φ.L X → StableSubgroupImage X A
def ElimInrFrameCondition_5 : Prop := elimInr fun {K} _ A _ => ∀ e g (Φ : frameInProof A g) (k : snocLast) (r : subgroupRingAut k →* DualCondition K) c X Y, MeasureSubgroupEquivCondition e r → StarRingEndContainsSpecialLinear c →
  X ^ card (idealMvPowerSeries_2 g) ≤ Y → DimFinrankCondition (Φ.L.comapSubmodule r) c X → TorsionCM Y A
def ElimInrFrameCondition_3 : Prop := elimInr fun A _ => ∀ (_ : frameInProof A A.dimension) X, TorsionCM X A → PGroupImageBound X A

end TorsionPoints
