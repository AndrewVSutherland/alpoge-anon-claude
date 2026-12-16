module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open Arithmetic.AbelianHeights.RelativeForm Arithmetic.AbelianHeights.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace Arithmetic.AbelianHeights.RelativeForm.DualSubfieldTheory

variable [Algebra AlgebraicClosureCarrier ℂ]

omit [Algebra AlgebraicClosureCarrier ℂ] in
theorem countableInProof_10 (K : GroundImpl) [NumberField K] : Countable K :=
  Finsupp.Countable.of_moduleFinite (R := ℚ)

omit [Algebra AlgebraicClosureCarrier ℂ] in
theorem countableSubfield_3 {S : Set ℂ} (hS : S.Countable) : Countable (Subfield.closure S) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max S).trans (max_le ?_ le_rfl)
  exact Cardinal.mk_le_aleph0_iff.2 hS.to_subtype

theorem algebraicIndependentGtAlgebraMap_2 {J : Type} {t : J → ℂ} (ht : AlgebraicIndependent AlgebraicClosureCarrier t)
    (a : J → AlgebraicClosureCarrier) {b : AlgebraicClosureCarrier} (hb : b ≠ 0) :
    AlgebraicIndependent AlgebraicClosureCarrier fun j => algebraMap AlgebraicClosureCarrier ℂ (a j) + algebraMap AlgebraicClosureCarrier ℂ b * t j := by
  set f : J → MvPolynomial J AlgebraicClosureCarrier := fun j =>
    MvPolynomial.C (a j) + MvPolynomial.C b * MvPolynomial.X j
  set g : J → MvPolynomial J AlgebraicClosureCarrier := fun j =>
    MvPolynomial.C (-(a j / b)) + MvPolynomial.C b⁻¹ * MvPolynomial.X j
  have hgf : ∀ p, MvPolynomial.bind₁ g (MvPolynomial.bind₁ f p) = p := by
    intro p
    have hX : (fun j => MvPolynomial.bind₁ g (f j)) = MvPolynomial.X := by
      funext j
      simp only [f, g, map_add, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
      rw [mul_add, ← add_assoc, ← MvPolynomial.C_mul, ← map_add, ← mul_assoc, ← MvPolynomial.C_mul,
        mul_inv_cancel₀ hb, map_one, one_mul]
      field_simp
      simp
    rw [MvPolynomial.bind₁_bind₁, hX, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [algebraicIndependent_iff]
  intro p hp
  have h0 : MvPolynomial.aeval t (MvPolynomial.bind₁ f p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    convert hp using 2
    ext j
    simp [f]
  rw [← hgf p, ht.eq_zero_of_aeval_eq_zero _ h0, map_zero]

theorem ratFuncEqOne (hD : IntermediateFieldAlgebraicCondition) {J : Type} {T : J → ℂ}
    (hT : AlgebraicIndependent AlgebraicClosureCarrier T) (c : J → ℂ) :
    ∃ D : Derivation AlgebraicClosureCarrier ℂ ℂ, ∀ j, D (T j) = c j := by
  obtain ⟨D, -, hDrestrict⟩ := (hD J T).1 ⊥ c (hT.extendScalars _)
  exact ⟨D, hDrestrict⟩

end Arithmetic.AbelianHeights.RelativeForm.DualSubfieldTheory
