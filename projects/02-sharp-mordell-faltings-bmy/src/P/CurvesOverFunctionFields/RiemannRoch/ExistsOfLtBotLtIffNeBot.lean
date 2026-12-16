import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

theorem existsOfLtBotLtIffNeBot : ArithmeticCondition_407 := by
  intro hX k F _ _ _ hF L hL
  obtain ⟨x, hxL, hExistsOfLtBotLtIffNeBot⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hL)
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c hc =>
    hExistsOfLtBotLtIffNeBot (IntermediateField.mem_bot.mpr ⟨c, hc.symm⟩)
  obtain ⟨htrImpl, hfin⟩ := hX k F x hxc
  set x' : L := ⟨x, hxL⟩
  set M : IntermediateField k L := IntermediateField.adjoin k {x'}
  let _ : Algebra M F := ((algebraMap L F).comp (algebraMap M L)).toAlgebra
  have _ : IsScalarTower M L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hmapImpl : M.map L.val = IntermediateField.adjoin k {x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let e : IntermediateField.adjoin k {x} ≃+* M :=
    ((M.equivMap L.val).trans (IntermediateField.equivOfEq hmapImpl)).symm.toRingEquiv
  have _ : FiniteDimensional M F :=
    Module.Finite.of_equiv_equiv e (RingEquiv.refl F) (by
      ext y
      obtain ⟨w, rfl⟩ := e.symm.surjective y
      have key : ((e.symm w : IntermediateField.adjoin k {x}) : F) = ((w : L) : F) := rfl
      simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.apply_symm_apply,
        RingEquiv.refl_apply]
      exact key.symm)
  have _ : FiniteDimensional L F := Module.Finite.of_restrictScalars_finite M L F
  refine ⟨⟨hF.isAlgClosedInProof, hF.charZeroInProof, x', ?_, FiniteDimensional.left M L F⟩, inferInstance⟩
  exact (transcendental_algebraMap_iff (A := F) (algebraMap L F).injective).mp htrImpl

end Arithmetic.FunctionFieldCurves
