import P.PointedCurveHeights.FunctionFieldModels.RegularConstants
import P.PointedCurveHeights.FunctionFieldModels.FMemSubmodule2

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.Field

namespace NumberFieldFinrankCondition
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : NumberFieldFinrankCondition F K g)

private theorem adjoinIffMvPolynomial_2 (R : Type) [CommRing R] [Algebra R K] (f : K) :
    f ∈ Algebra.adjoin R {D.φ.1} ↔ f ∈ Submodule.span R (Set.range fun i : ℕ => (D.φ ^ i).1) := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]
  simp

private theorem linearIndependentGtPow_17 : LinearIndependent D.κ fun i : ℕ => D.ρ (D.φ ^ i) := by
  have := (Polynomial.basisMonomials D.κ).linearIndependent.map' (Polynomial.aeval (D.ρ D.φ)).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 D.transcendentalFiniteDimensional.1))
  simpa [Function.comp_def] using this

theorem xMemAdjoin {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) (hV : f ∈ D.V) :
    f ∈ Algebra.adjoin D.O {D.φ.1} := by
  exact (D.adjoinIffMvPolynomial_2 _ _).2 (fMemSubmodule_2 D.valuationIff_12 D.algebraMapMembership_10 D.linearIndependentGtPow_17
    (fun a h => (D.algebraMapMembership a).1 h) ((D.adjoinIffMvPolynomial_2 _ _).1 hf) hV)

theorem valuationIdentity_107 {f : K} (hf : f ∈ Algebra.adjoin F {D.φ.1}) :
    ∃ a : F, D.V.valuation f = D.V.valuation (algebraMap F K a) := by
  exact valuationIdentity_38 D.valuationIff_12 D.algebraMapMembership_10 D.linearIndependentGtPow_17 ((D.adjoinIffMvPolynomial_2 _ _).1 hf)

theorem mvPolynomialDistinct_2 {f : K} (hf : f ∈ F⟮D.φ.1⟯) : ∃ q ∈ Algebra.adjoin D.O {D.φ.1},
    D.V.valuation q = 1 ∧ q * f ∈ Algebra.adjoin F {D.φ.1} := by
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
  obtain rfl | h0 := eq_or_ne q 0
  · exact ⟨1, one_mem _, map_one _, by simp⟩
  obtain ⟨a, ha⟩ := D.valuationIdentity_107 hq
  have hvImpl : D.V.valuation (algebraMap F K a⁻¹ * q) = 1 := by
    rw [map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ ((map_ne_zero _).2 h0)]
  refine ⟨_, D.xMemAdjoin (mul_mem (algebraMap_mem _ _) hq) ((D.V.valuation_le_one_iff _).1 hvImpl.le), hvImpl, ?_⟩
  rw [mul_assoc, mul_div_cancel₀ _ h0]
  exact mul_mem (algebraMap_mem _ _) hp

theorem algebraMapMembership_25 (f : D.V) (hf : f.1 ∈ (algebraMap F⟮D.φ.1⟯ K).range) :
    D.ρ f ∈ (algebraMap D.κ⟮D.ρ D.φ⟯ D.L).range := by
  obtain ⟨⟨x, hx⟩, e⟩ := hf
  obtain rfl : x = f.1 := e
  obtain ⟨q, hq, hvImpl, hp⟩ := D.mvPolynomialDistinct_2 hx
  let Q : D.V := ⟨q, D.fMemO_2 hq⟩
  have h0 : D.ρ Q ≠ 0 := fun h => ((D.valuationIff_12 Q).1 h).ne hvImpl
  refine ⟨⟨D.ρ f, IntermediateField.mem_adjoin_iff_div.2 ⟨_, D.adjoinMembership_12 (Q * f)
    (D.xMemAdjoin hp (Q * f).2), _, D.adjoinMembership_12 Q hq, ?_⟩⟩, rfl⟩
  rw [map_mul, mul_div_cancel_left₀ _ h0]

end NumberFieldFinrankCondition

end Arithmetic.MilnorWood.Field
