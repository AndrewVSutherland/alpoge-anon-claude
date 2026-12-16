module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm.DualAdjoinLeIffTheory
open Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.SmoothPlaces NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
theorem oneBound_238 [Algebra AlgebraicClosureCarrier ℂ] {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ} {v : Valuation F ℝ≥0}
    {T : Fin g → F} (hT : OrthonormalCondition v T) (a : F →ₐ[AlgebraicClosureCarrier] ℂ) (w : Valuation ℂ ℝ≥0) (hw : ∀ y, w (a y) = v y)
    (D : Derivation AlgebraicClosureCarrier ℂ ℂ) (hD : ∀ j, w (D (a (T j))) ≤ 1) (y : F) (hy : v y ≤ 1) : w (D (a y)) ≤ 1 := by
  let _ : Algebra F ℂ := a.toRingHom.toAlgebra
  have hsmulImpl : ∀ (x : F) (z : ℂ), x • z = a x * z := fun x z => Algebra.smul_def x z
  have _ : IsScalarTower AlgebraicClosureCarrier F ℂ := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  let D' : Derivation AlgebraicClosureCarrier F ℂ := Derivation.mk' (D.toLinearMap ∘ₗ a.toLinearMap) fun x z => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hsmulImpl]
    exact D.leibniz (a x) (a z)
  obtain ⟨c, hc, hDy⟩ := hT.span y hy
  have key : D (a y) = ∑ i, a (c i) * D (a (T i)) := by
    have h1 := congrArg D'.liftKaehlerDifferential hDy
    simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul, hsmulImpl] at h1
    exact h1
  rw [key]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, hw]
  exact mul_le_one' (hc i) (hD i)

end Arithmetic.AbelianHeights.RelativeForm.DualAdjoinLeIffTheory
