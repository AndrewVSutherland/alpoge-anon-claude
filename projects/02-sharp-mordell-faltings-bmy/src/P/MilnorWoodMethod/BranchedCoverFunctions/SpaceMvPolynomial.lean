import P.MilnorWoodMethod.BranchedCoverFunctions.MvPolynomialEvalXGt
import P.MilnorWoodMethod.BranchedCoverFunctions.MvPolynomialNeZero
import P.MilnorWoodMethod.BranchedCoverFunctions.EvalDistinctEqComapSubmodule2

noncomputable section

open Set

namespace Arithmetic.MilnorWood.FormsL2Norm
open Hyperbolic (Space)

open EventuallyImpDistribLeftMetricTheory in
theorem spaceMvPolynomial_2 : ModelConditionCondition_68 := by
  intro l k d m B _ U u E hk hU hu hE h
  obtain ⟨Q, hQ⟩ := spaceNeMvPolynomial l hU hE
  have hΔ : ∀ ξ : Space 2, MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 ↔
      MvPolynomial.eval (algebraMapIdentity ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.detLogIff (algebraMapIdentity ξ), ∑ i, E i x * ξ 1 ^ (i : ℕ) ≠ 0 := fun ξ => by
    rw [map_mul, mvPolynomialIdentity_112, mul_ne_zero_iff]
    exact and_congr_right (hQ ξ)
  have hs : SpaceMvPolynomialCondition_4 U u (MvPolynomial.rename (fun _ => 0) U.Δ * Q) := fun ξ hξ =>
    ⟨((hΔ ξ).1 hξ).1, fun x hx => (h x hx.1).2 _ (((hΔ ξ).1 hξ).2 x hx)⟩
  have ht : ∀ v : Space 1, MvPolynomial.eval v U.Δ ≠ 0 →
      ∃ t, MvPolynomial.eval ![v 0, t] (MvPolynomial.rename (fun _ => 0) U.Δ * Q) ≠ 0 := fun v hvImpl =>
    (sumNeZero_5 hU (fun x hx => (h x hx).1) v).imp fun t ht => (hΔ _).2 (by rw [vIdentity_13]; exact ⟨hvImpl, ht⟩)
  have h₀ : MvPolynomial.rename (fun _ => 0) U.Δ * Q ≠ 0 := fun e => by
    obtain ⟨v, hvImpl⟩ := BranchedCoverAnalysis.evalNeZero hU.1
    obtain ⟨t, ht⟩ := ht v hvImpl
    exact ht (by rw [e, map_zero])
  have hu' := fun p => (hu p).1
  refine ⟨mvPolynomialEval_15 U u _, ⟨hU, continuousOnExistsSpace l hk hU hu' hs h₀, continuous_fst.continuousOn,
    fun z hz => ⟨hz.1, rfl⟩, fun x hx => ?_⟩, fun _ => rfl, mvPolynomialEvalXGt hk (differentiableOnGt_5 l hk hU hu' hs h₀) fun p =>
      mvPolynomialGt_22 (hu p) (fderivIdentityAnalyticAtGt l hk hU hu' hs h₀ (hu' p)), fun f hf => fderivIdentityAnalyticAtGt l hk hU hu' hs h₀ hf,
    fun z hz => ((hΔ _).1 hz.2.1).2 z.1 ⟨hz.1, (vIdentity_13 _ _).symm⟩, rfl⟩
  obtain ⟨t, ht⟩ := ht _ (hU.2.1 x hx)
  exact mvPolynomialNeZero ht

end Arithmetic.MilnorWood.FormsL2Norm
