import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities

namespace ExplicitAbelianVarieties.ThetaHeights.IndexLatticeConditionCondition

open GaloisIsCommMonObjOfIsProperOfTheory

theorem existsToAlgebraToRatAlgHom {F : Type} [Field F] [NumberField F] (ψ : F →+* ℂ) (e : AlgebraicNumbers →+* ℂ) :
    ∃ φ : F →+* AlgebraicNumbers, e.comp φ = ψ := by
  let : Algebra AlgebraicNumbers ℂ := e.toAlgebra
  have hmem : ∀ x : F, ψ x ∈ e.range := by
    intro x
    have hx : IsIntegral ℚ (ψ x) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) x).map ψ.toRatAlgHom
    have hx' : IsIntegral AlgebraicNumbers (ψ x) := hx.tower_top
    exact minpoly.mem_range_of_degree_eq_one AlgebraicNumbers (ψ x)
      (IsAlgClosed.degree_eq_one_of_irreducible AlgebraicNumbers (minpoly.irreducible hx'))
  let σ : AlgebraicNumbers ≃+* e.range :=
    RingEquiv.ofBijective e.rangeRestrict
      ⟨fun a b h => e.injective (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  refine ⟨σ.symm.toRingHom.comp (ψ.codRestrict e.range hmem), ?_⟩
  ext x
  exact congrArg Subtype.val (σ.apply_symm_apply ⟨ψ x, hmem x⟩)

end ExplicitAbelianVarieties.ThetaHeights.IndexLatticeConditionCondition
