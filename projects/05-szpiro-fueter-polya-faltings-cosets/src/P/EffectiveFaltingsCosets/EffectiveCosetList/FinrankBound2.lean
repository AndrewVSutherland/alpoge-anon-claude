module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.FinrankLeProd

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_2
open Module

theorem finrankBound_53 {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    (F₁ : IntermediateField F E) [NumberField F₁] {ν : Type} [Fintype ν] (e : ν → E) (ddImpl : ν → ℕ)
    (hd : ∀ l, ∃ p : Polynomial F₁, p ≠ 0 ∧ p.natDegree ≤ ddImpl l ∧ Polynomial.aeval (e l) p = 0) :
    ∃ (F' : IntermediateField F E) (_ : NumberField F'), F₁ ≤ F' ∧ (∀ l, e l ∈ F') ∧
      finrank F F' ≤ finrank F F₁ * ∏ l, ddImpl l := by
  classical
  obtain ⟨F'', hEquivPermEqBy, he, hdegImpl⟩ := GPointConditionCondition_2.finrankLeProd_2 (F := F₁) (E := E) e ddImpl hd
  have : NumberField F'' := hEquivPermEqBy
  let φ : F'' ≃ₐ[F] F''.restrictScalars F :=
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun x => ⟨x, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have : NumberField (F''.restrictScalars F) := NumberField.of_ringEquiv _ _ φ.toRingEquiv
  refine ⟨F''.restrictScalars F, inferInstance, fun x hx => ?_, he, ?_⟩
  · exact (IntermediateField.mem_restrictScalars F).2 (by simpa using F''.algebraMap_mem ⟨x, hx⟩)
  · have : Module.Free F₁ F'' := Module.Free.of_divisionRing F₁ F''
    rw [← φ.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank F F₁ F'']
    exact Nat.mul_le_mul_left _ hdegImpl

end Corollaries.LogCotangent.GCondition_2
