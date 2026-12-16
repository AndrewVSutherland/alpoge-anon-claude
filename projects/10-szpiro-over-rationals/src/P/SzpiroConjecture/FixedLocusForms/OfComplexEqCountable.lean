module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem ofComplexEqCountable {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ}
    (ha : a 1 ≠ 0) (hf : QExpansionCoeffCondition f a) (σ : SL(2, ℤ)) :
    {z : ℂ | 0 < z.im ∧ ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) (ofComplex z) = 0}.Countable := by
  set g : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] σ with hgdef
  have hg := (ModularFormClass.holo f).slash 2 (σ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ← hgdef] at hg
  have hg0 : g ≠ 0 := by
    intro h
    have hback : g ∣[(2 : ℤ)] σ⁻¹ = (f : ℍ → ℂ) := by
      rw [hgdef, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    have rEqZero : (f : ℍ → ℂ) = 0 := by
      rw [← hback, h, SlashAction.zero_slash]
    have h1 := hf 1
    rw [rEqZero, qExpansion_zero, map_zero] at h1
    exact ha (by exact_mod_cast h1.symm)
  have hS : {τ : ℍ | g τ = 0}.Countable := by
    have : DiscreteTopology {τ : ℍ | g τ = 0} := by
      rw [discreteTopology_subtype_iff]
      intro τ _
      refine Filter.inf_principal_eq_bot.mpr ?_
      by_contra hNeInProof
      refine hg0 (eq_zero_of_frequently hg (τ := τ) ?_)
      exact hNeInProof
    exact Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete
  refine (hS.image ((↑) : ℍ → ℂ)).mono ?_
  rintro z ⟨hz, hz0Impl⟩
  exact ⟨ofComplex z, hz0Impl, by rw [ofComplex_apply_of_im_pos hz]⟩

end Corollaries
