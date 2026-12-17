import P.FaltingsHeightBounds.SmoothModels.IntermediateFieldAlgebraicClosure4
import P.FaltingsHeightBounds.SmoothModels.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open CategoryTheory AlgebraicGeometry NumberField Neron Dual AlgebraicNumberSetting AllData ChartsAndUniformization MvPolynomial ExplicitAbelianVarieties

def AlgebraMapHahnSeriesCondition {O ι R : Type} [CommRing O] [CommRing R] {I : Ideal (MvPolynomial ι O)} (M : IdealMvPolynomialSpaceProjData I)
    (Q : Spec (.of R) ⟶ M.space.left) (e : O →+* R) (y : ι → R) : Prop := ∃ (k : ι) (u : Rˣ) (α : M.ring k →+* R),
  Q = Spec.map (CommRingCat.ofHom α) ≫ M.chartImpl k ∧ (∀ o, α (M.pNeTotalDegree k (C o)) = e o) ∧ ∀ i, y i = u * α (M.pNeTotalDegree k (X i))

def aevalEqAlgebraMap {O : Type} [CommRing O] (a : O) : WeierstrassCurve.Projective O := ⟨a, 0, 1, 0, 0⟩

def NumberFieldWeierstrassCurveCondition_114 : Prop := ∀ (K : snocLast) [NumberField K] (W : WeierstrassCurve.Projective K) [W.IsElliptic],
  ∃ (A : OverSpecGrpGaloisData K) (c : OverSpecOpensData A.X (Fin 3)) (θ : AllData.MatrixMvPolynomialMatrixZeroLocus A ≃+ (W.baseChange AlgebraicNumbers).toProjective.Point), AllData.dim A = 1 ∧
    IsUnitRelativeInequalityAtCondition A c W.polynomial ∧ ∀ P, ∃ y, c.IsHomogeneousCoordsOf P.xIdentity_2 y ∧ (θ P).point = ⟦y⟧

def NumberFieldWeierstrassCurveCondition_94 : Prop := ∀ (K : snocLast) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : OverSpecGrpGaloisData K)
  (c : OverSpecOpensData A.X (Fin 3)), IsUnit W.Δ → IsUnitRelativeInequalityAtCondition A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    ∃ (M : IdealMvPolynomialSpaceProjData (Ideal.span {W.polynomial})) (j : A.X.left ⟶ M.space.left), Smooth M.space.hom ∧
      IsReduced M.space.left ∧ IsPullback j A.X.hom M.space.hom (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) ∧
      ∀ (R : Type) [CommRing R] (e : K →+* R) (P : Pt A e) y, c.IsHomogeneousCoordsOf P.xIdentity_2 y →
        AlgebraMapHahnSeriesCondition M (P.xIdentity_2 ≫ j) (e.comp (algebraMap (𝓞 K) K)) y

def MvPolynomialIsHomogeneousCondition_100 : Prop := ∀ (O : Type) [CommRing O] (a : O) (n : ℕ), 0 < n → ∃ (N : ℕ) (d : Fin N → ℕ)
  (p : Fin N → Fin 3 → MvPolynomial (Fin 3) O), (∀ α i, (p α i).IsHomogeneous (d α)) ∧
    ∀ (F : Type) [Field F] (e : O →+* F) (P : (aevalEqAlgebraMap (e a)).Point) (y z : Fin 3 → F), P.point = ⟦y⟧ →
      (n • P).point = ⟦z⟧ → (∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0

def PointCondition : Prop := MvPolynomialIsHomogeneousCondition_100 → ∀ (F : Type) [Field F] (a : F) (n : ℕ), a ^ 3 = 28 → 0 < n →
  {P : (aevalEqAlgebraMap a).Point | n • P = 0}.Finite

def MvPolynomialIdealCondition_5 : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : IdealMvPolynomialSpaceProjData (Ideal.span {f})),
  f.IsHomogeneous d₀ → (∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, AlgebraMapHahnSeriesCondition M Q e y) ∧
    ∀ e y, AlgebraMapHahnSeriesCondition M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', AlgebraMapHahnSeriesCondition M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)) ∧
  ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O), IsReduced M.space.left →
    (∀ α i, (p α i).IsHomogeneous (d α)) → (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, AlgebraMapHahnSeriesCondition M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → AlgebraMapHahnSeriesCondition M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

def SmoothModelCondition_2 {K : Type} [Field K] (A : AbelianVariety K) : Prop :=
  ∃ 𝒩 : SmoothModel A (𝓞 K), SurjectiveLocallyQuasiFinite 𝒩

def PointConditionNumberFieldCondition : Prop := NumberFieldWeierstrassCurveCondition_114 → NumberFieldWeierstrassCurveCondition_94 → MvPolynomialIsHomogeneousCondition_100 → PointCondition → MvPolynomialIdealCondition_5 →
  ∃ (K : snocLast) (_ : NumberField K) (A : AbelianVariety K), A.dim = 1 ∧ SmoothModelCondition_2 A

def NumberFieldAbelianVarietyCondition_14 : Prop :=
  (∃ (K : snocLast) (_ : NumberField K) (A : AbelianVariety K), A.dim = 1 ∧ SmoothModelCondition_2 A) → IntermediateFieldAlgebraicClosure_30

end Arithmetic.AbelianHeights.SmoothPlaces
