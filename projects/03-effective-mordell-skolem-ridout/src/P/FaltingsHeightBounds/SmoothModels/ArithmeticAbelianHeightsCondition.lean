import P.FaltingsHeightBounds.SmoothModels.IntermediateFieldAlgebraicClosure
import P.EffectiveAbelianVarieties.EtaleCoordinates.MatrixLinearIndependentConditionConst
import P.EffectiveAbelianVarieties.ComplexUniformization.AddBound
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open AlgebraicGeometry NumberField Neron AlgebraicNumberSetting AllData ChartsAndUniformization MvPolynomial

def SmoothModelIsProperCondition_2 {K : Type} [Field K] (A : AbelianVariety K) : Prop := ∃ 𝒩 : SmoothModel A (𝓞 K), IsProper 𝒩.hom

def NumberFieldAbelianVarietyCondition_13 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (a : K →+* L)
  (A : AbelianVariety K), SmoothModelIsProperCondition_2 A → ∃ (A' : AbelianVariety L) (ψ : A.functionField →+* A'.functionField),
    IsCompositum a (algebraMap K _) (algebraMap L _) ψ ∧ SmoothModelIsProperCondition_2 A'

def NumberFieldAbelianVarietyCondition_11 : Prop := ∀ (K : snocLast) [NumberField K], (∃ A : AbelianVariety K, A.dim = 0 ∧ SmoothModelIsProperCondition_2 A) ∧
  ∀ A B : AbelianVariety K, SmoothModelIsProperCondition_2 A → SmoothModelIsProperCondition_2 B →
    ∃ C : AbelianVariety K, C.dim = A.dim + B.dim ∧ SmoothModelIsProperCondition_2 C

def WeierstrassCurveProjectiveCondition_2 : Prop := ∀ (W : WeierstrassCurve.Projective AlgebraicNumbers) [W.IsElliptic] (x : W.Point → Fin 3 → AlgebraicNumbers),
  (∀ P, P.point = ⟦x P⟧) →
    ModelCondition (RingHom.id AlgebraicNumbers) (fun (a : W.Point × W.Point) (j : Fin 2) => x (![a.1, a.2] j)) fun a => x (a.1 - a.2)

def WeierstrassCurveProjectiveCondition_3 : Prop := ∀ (W : WeierstrassCurve.Projective AlgebraicNumbers) [W.IsElliptic], Prime W.polynomial ∧
  (∀ p : MvPolynomial (Fin 3) AlgebraicNumbers, (∀ y, W.Equation y → eval y p = 0) → W.polynomial ∣ p) ∧
  (∀ y, y ≠ 0 → W.Equation y → W.Nonsingular y) ∧ Nat.card {P : W.Point // 2 • P = 0} = 4

def IsUnitRelativeInequalityAtCondition {K : snocLast} (A : OverSpecGrpGaloisData K) (c : OverSpecOpensData A.X (Fin 3)) (f : MvPolynomial (Fin 3) K) : Prop :=
  ∀ (R : Type) [CommRing R] (e : K →+* R) (y : Fin 3 → R), (∃ j, IsUnit (y j)) →
    ((∃ P : Pt A e, c.IsHomogeneousCoordsOf P.xIdentity_2 y) ↔ eval₂ e y f = 0)

def NumberFieldWeierstrassCurveCondition_52 : Prop := WeierstrassCurveProjectiveCondition_2 → WeierstrassCurveProjectiveCondition_3 → ∀ (K : snocLast) [NumberField K] (W : WeierstrassCurve.Projective K)
  [W.IsElliptic], ∃ (A : OverSpecGrpGaloisData K) (c : OverSpecOpensData A.X (Fin 3)), AllData.dim A = 1 ∧ IsUnitRelativeInequalityAtCondition A c W.polynomial

def WeierstrassCurveProjectiveCondition : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] (W : WeierstrassCurve.Projective O)
  (k : Fin 3) (φ : MvPolynomial (Fin 3) O →ₐ[O] B), IsUnit W.Δ → Function.Surjective φ →
    RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} → Algebra.Smooth O B

def NumberFieldWeierstrassCurveCondition_32 : Prop := WeierstrassCurveProjectiveCondition → ∀ (K : snocLast) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : OverSpecGrpGaloisData K)
  (c : OverSpecOpensData A.X (Fin 3)), IsUnit W.Δ → IsUnitRelativeInequalityAtCondition A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    SmoothModelIsProperCondition_2 (⟨A.X, A.grp, A.proper, A.integral⟩ : AbelianVariety K)

def ArithmeticAbelianHeightsCondition_70 : Prop := NumberFieldAbelianVarietyCondition_13 → NumberFieldAbelianVarietyCondition_11 → WeierstrassCurveProjectiveCondition_2 → WeierstrassCurveProjectiveCondition_3 → NumberFieldWeierstrassCurveCondition_52 → WeierstrassCurveProjectiveCondition →
  NumberFieldWeierstrassCurveCondition_32 → IntermediateFieldAlgebraicClosure_28

end Arithmetic.AbelianHeights.Dual
