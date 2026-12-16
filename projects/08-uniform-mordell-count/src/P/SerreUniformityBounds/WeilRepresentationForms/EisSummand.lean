module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries AbcStatement Real UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace ArithmeticVariantsCondition_74

private theorem gammaMembership (p : ℕ) :
    (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

theorem qExpansionIdentity_9 (hE : PrimeZModCondition_42) {p k : ℕ} [Fact p.Prime] (hk : 3 ≤ k)
    (a : Fin 2 → ZMod p) (g : ModularForm (Gamma p) k)
    (hg : ∀ τ, (2 * π * Complex.I) ^ k * g τ = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0) (m : ℕ) :
    (qExpansion p g).coeff m = factorialZMod p k a m := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hNeInProof : (2 * π * Complex.I) ^ k ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  refine (ModularFormClass.qExpansion_coeff_unique hp (gammaMembership p) (fun τ => ?_) m).symm
  have hτ : g τ = ((2 * π * Complex.I) ^ k)⁻¹ * ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand k v τ else 0 := by
    rw [← hg τ, inv_mul_cancel_left₀ hNeInProof]
  rw [hτ]
  simpa only [smul_eq_mul] using hE p k a τ hk

end ArithmeticVariantsCondition_74

theorem eisSummandInProof : ArithmeticVariantsCondition_74 := by
  intro hF hE hG p k _ hk
  choose g hg using hF p k hk
  refine ⟨g, hg, fun σ t ht a m => ?_⟩
  rw [ArithmeticVariantsCondition_74.qExpansionIdentity_9 hE hk a (g a) (hg a) m,
    ArithmeticVariantsCondition_74.qExpansionIdentity_9 hE hk _ (g _) (hg _) m]
  exact hG p k σ t ht a m

end Arithmetic.Variants.ModularFormHeights
