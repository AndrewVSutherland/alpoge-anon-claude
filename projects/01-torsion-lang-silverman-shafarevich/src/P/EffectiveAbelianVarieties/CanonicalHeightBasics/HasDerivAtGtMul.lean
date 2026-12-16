import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.TranscendenceValuations.ProjectiveEndomorphisms.ArithmeticAction
set_option autoImplicit false

open Module in
theorem CanonicalHeights.P.hasDerivAtGtMul : CanonicalHeights.supportMonomial_2 := by
  intro ι F _ _ _ i y
  have := Fintype.ofFinite ι
  have f : FiniteDimensional ℚ i.toRatAlgHom.fieldRange := (AlgHom.equivFieldRange _).toLinearEquiv.finiteDimensional
  have n : NumberField i.toRatAlgHom.fieldRange := { to_finiteDimensional := f }
  unfold CanonicalHeights.ht
  refine IsGreatest.csSup_eq ⟨⟨i.toRatAlgHom.fieldRange, n, i.codRestrict i.toRatAlgHom.fieldRange (fun a => ⟨a, rfl⟩) ∘ y, rfl, (ProjectiveDynamics.divEqDivIffNeEq _ y).symm⟩, ?_⟩
  rintro _ ⟨K, _, z, e, rfl⟩
  refine le_of_eq ?_
  have : FiniteDimensional ℚ K := NumberField.to_finiteDimensional
  have : NumberField (K ⊔ i.toRatAlgHom.fieldRange : CanonicalHeights.intermediateFieldAlgebraicNumbers_2) := { to_finiteDimensional := IntermediateField.finiteDimensional_sup _ _ }
  exact (ProjectiveDynamics.divEqDivIffNeEq (IntermediateField.inclusion (le_sup_left : K ≤ K ⊔ i.toRatAlgHom.fieldRange)).toRingHom z).symm.trans
    ((congrArg ProjectiveDynamics.varLocalHeight (funext fun j => Subtype.ext (congrFun e j).symm)).trans
      (ProjectiveDynamics.divEqDivIffNeEq (i.codRestrict (K ⊔ i.toRatAlgHom.fieldRange : CanonicalHeights.intermediateFieldAlgebraicNumbers_2) fun a => (le_sup_right : i.toRatAlgHom.fieldRange ≤ K ⊔ i.toRatAlgHom.fieldRange) (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)) y))
