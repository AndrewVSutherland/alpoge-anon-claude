module
public import P.FaltingsHeightBounds.ThetaAffineCharts.NumberFieldLogCondition

noncomputable section

namespace Arithmetic.AbelianHeights

private theorem normalIntermediateField {K L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (h : K ≤ L) (hs : AlgebraicClosureCondition K L) : Normal K (IntermediateField.extendScalars h) := by
  refine IntermediateField.normal_iff_forall_map_le'.2 fun σ x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hx
  exact hs (σ.restrictScalars ℚ) (fun k ↦ σ.commutes k) y hy

private def letIInProof_62 {K L : IntermediateField ℚ (AlgebraicClosure ℚ)} (h : K ≤ L) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IntermediateField.extendScalars h ≃ₐ[K] L :=
  letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { toFun := fun x ↦ ⟨x.1, x.2⟩
    invFun := fun x ↦ ⟨x.1, x.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl
    commutes' := fun _ ↦ rfl }

public theorem intermediateFieldInclusion_2 : IntermediateFieldAlgebraicClosure_27 := by
  intro K L _ h hs
  let : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have := normalIntermediateField h hs
  have : IsGalois K (IntermediateField.extendScalars h) := IsGalois.mk
  exact IsGalois.of_algEquiv (letIInProof_62 h)

end Arithmetic.AbelianHeights
