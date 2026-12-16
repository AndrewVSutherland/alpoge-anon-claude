module
public import P.VarietiesOverNumberFields.ProjBasicOpens.OpensConditionCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma bijectiveAlgebraMap_2 :
    Function.Bijective (algebraMap ℚ (submoduleMvPolynomial_5 0)) := by
  refine ⟨fun a b h => C_injective (Fin 2) ℚ (by simpa using congrArg Subtype.val h), ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨c, rfl⟩ : ∃ c, p = C c :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hp)⟩
  exact ⟨c, rfl⟩

theorem finiteTypeMvPolynomial_2 : IsProperSchemeSpecCondition := by
  have : Algebra.FiniteType (submoduleMvPolynomial_5 0) (MvPolynomial (Fin 2) ℚ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _
  have : IsIso (CommRingCat.ofHom (algebraMap ℚ (submoduleMvPolynomial_5 0))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 bijectiveAlgebraMap_2
  unfold IsProperSchemeSpecCondition schemeSpec
  infer_instance

end Arithmetic.V.SchemeSetting
