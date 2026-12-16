module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition
public import Mathlib.RingTheory.Flat.Equalizer

@[expose] public section

namespace Arithmetic.AbelianHeights.UniformCechExactness

universe u

private theorem flatInProof_12 {B M : Type u} [CommRing B] [AddCommGroup M] [Module B M]
    (p : Submodule B M) [Module.Flat B M] [Module.Flat B (M ⧸ p)] : Module.Flat B p := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ L hL
  have h : Function.Injective (TensorProduct.map L p.subtype) := by
    rw [← LinearMap.rTensor_comp_lTensor]
    exact (Module.Flat.rTensor_preserves_injective_linearMap L hL).comp
      (LinearMap.lTensor_injective_of_exact_of_flat p.mkQ p.mkQ_surjective p.subtype
        p.injective_subtype (LinearMap.exact_subtype_mkQ p) N)
  rw [← LinearMap.lTensor_comp_rTensor, LinearMap.coe_comp] at h
  exact h.of_comp

theorem flatLinearMap : LinearMapRangeCondition_3.{u} := by
  intro B P Q R _ _ _ _ _ _ _ f g hfg _ _ _
  refine ⟨?_, fun B' _ _ ↦ ?_⟩
  · have := flatInProof_12 (LinearMap.range g)
    exact .of_linearEquiv ((Submodule.quotEquivOfEq _ _ hfg).trans g.quotKerEquivRange)
  have hexact : Function.Exact (f.lTensor B') (g.rangeRestrict.lTensor B') :=
    lTensor_exact B' (LinearMap.exact_iff.mpr (by rw [LinearMap.ker_rangeRestrict, hfg]))
      g.surjective_rangeRestrict
  have hinj : Function.Injective ((LinearMap.range g).subtype.lTensor B') :=
    LinearMap.lTensor_injective_of_exact_of_flat (LinearMap.range g).mkQ
      (Submodule.mkQ_surjective _) _ (Submodule.injective_subtype _)
      (LinearMap.exact_subtype_mkQ _) B'
  have hg : g.lTensor B' =
      (LinearMap.range g).subtype.lTensor B' ∘ₗ g.rangeRestrict.lTensor B' := by
    rw [← LinearMap.lTensor_comp, LinearMap.subtype_comp_rangeRestrict]
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.baseChange_eq_ltensor, hg,
    LinearMap.comp_apply, hinj.eq_iff' (map_zero _)]
  exact ((hexact x).trans Set.mem_range).symm

end Arithmetic.AbelianHeights.UniformCechExactness
