import P.FaltingsHeightBounds.SmoothModels.NumberFieldAbelianVarietyCondition

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.MvPolynomialIdealCondition_5
open CategoryTheory AlgebraicGeometry MvPolynomial ExplicitAbelianVarieties

def PointsSpanCondition {O ι : Type} [CommRing O] {f : MvPolynomial ι O} (M : IdealMvPolynomialSpaceProjData (Ideal.span {f})) : Prop :=
  ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, AlgebraMapHahnSeriesCondition M Q e y) ∧
    ∀ e y, AlgebraMapHahnSeriesCondition M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', AlgebraMapHahnSeriesCondition M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)

def PointsImpl : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : IdealMvPolynomialSpaceProjData (Ideal.span {f})),
  f.IsHomogeneous d₀ → PointsSpanCondition M

def IdealMvPolynomialBaseDenData : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : IdealMvPolynomialSpaceProjData (Ideal.span {f})),
  f.IsHomogeneous d₀ → PointsSpanCondition M → ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O),
    IsReduced M.space.left → (∀ α i, (p α i).IsHomogeneous (d α)) →
    (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, AlgebraMapHahnSeriesCondition M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → AlgebraMapHahnSeriesCondition M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

theorem neron (hP : PointsImpl) (hM : IdealMvPolynomialBaseDenData) : MvPolynomialIdealCondition_5 := fun O ι _ f d₀ M hf =>
  ⟨hP O ι f d₀ M hf, hM O ι f d₀ M hf (hP O ι f d₀ M hf)⟩

end Arithmetic.AbelianHeights.SmoothPlaces.MvPolynomialIdealCondition_5
