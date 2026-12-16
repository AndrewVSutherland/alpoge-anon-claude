module
public import P.VarietiesOverNumberFields.ProjBasicOpens.OpensConditionCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma homogeneousLocalizationNeZero :
    HomogeneousLocalization.Away.mk submoduleMvPolynomial_5 (mvPolynomialMembership_5 0) 1 (X 1)
      (by simpa using mvPolynomialMembership_5 1) ≠ 0 := by
  intro h
  have h' := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at h'
  obtain ⟨⟨m, hm⟩, hm0⟩ := h'
  obtain ⟨k, rfl⟩ := hm
  simp only [mul_eq_zero, pow_eq_zero_iff', X_ne_zero, false_and, or_self] at hm0

theorem unfoldFunctionField : IsIntegralSchemeCondition := by
  intro _ _ h
  apply homogeneousLocalizationNeZero
  unfold functionFieldInProof_2 at h
  have h1 := ((Scheme.germToFunctionField_injective schemeInProof_2 (opensInProof_2 0)).eq_iff'
    (map_zero _)).mp h
  have h2 := congrArg
    (Proj.basicOpenIsoAway submoduleMvPolynomial_5 (X 0) (mvPolynomialMembership_5 0) one_pos).inv.hom h1
  simpa using h2

end Arithmetic.V.SchemeSetting
