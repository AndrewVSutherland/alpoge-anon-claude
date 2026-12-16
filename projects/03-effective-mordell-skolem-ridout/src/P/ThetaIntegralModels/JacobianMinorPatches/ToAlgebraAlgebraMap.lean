module

public import P.ThetaIntegralModels.JacobianMinorPatches.LinearOrderChartCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K] (T : Type) [CommRing T] [Algebra B T]

private theorem adjoinEqTop_35 (y : ι → K) (o : ι) :
    Algebra.adjoin B (Set.range fun a => (⟨y a / y o, chartMembership y a o⟩ : chartImpl B y o)) = ⊤ := by
  apply Subalgebra.map_injective (f := (chartImpl B y o).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
  rfl

private theorem oneIdentity_401 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) :
    unitsTensorProduct B T hy o o = 1 := by
  have h : valInvSubtype B hy o o = 1 := Units.ext (Subtype.ext (div_self (hy o)))
  simp [unitsTensorProduct, h]

private theorem tensorProductIdentity {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) :
    (Algebra.TensorProduct.map (AlgHom.id T T) (chartInProof B y o)).range =
      subalgebraInProof_24 T (unitsTensorProduct B T hy o) o := by
  rw [← Algebra.map_top,
    ← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := T) _ (adjoinEqTop_35 y o),
    AlgHom.map_adjoin, Set.image_image, ← Set.range_comp, subalgebraInProof_24, oneIdentity_401, inv_one]
  congr 2
  funext a
  simp only [mul_one]
  rfl

theorem toAlgebraAlgebraMap_2 : ChartAlgebraMapCondition := by
  intro B K ι T A _ _ _ _ _ _ y hy o x e hc he
  let _ := x.toAlgebra
  let _ : Algebra B A := (x.comp (algebraMap B T)).toAlgebra
  have : IsScalarTower B T A := IsScalarTower.of_algebraMap_eq' rfl
  let g : chartImpl B y o →ₐ[B] A := { e with commutes' := he }
  let f := (AlgHom.liftEquiv B T (chartImpl B y o) A g).comp
    ((AlgEquiv.ofInjective _ (hc o)).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (tensorProductIdentity T hy o).symm).toAlgHom)
  exact ⟨f.toRingHom, f.commutes⟩

end Arithmetic.AbelianHeights.MinorPatches
