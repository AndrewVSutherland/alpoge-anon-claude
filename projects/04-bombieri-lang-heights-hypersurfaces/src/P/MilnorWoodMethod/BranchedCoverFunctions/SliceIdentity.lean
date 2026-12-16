import P.MilnorWoodMethod.BranchedCoverFunctions.ProdEqMvPolynomial
import P.MilnorWoodMethod.BranchedCoverFunctions.BijOnIsOpenImage
import P.MilnorWoodMethod.BranchedCoverFunctions.EvalDistinctEqComapSubmodule

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace SliceDifferentiableOnTheory

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} {a : Space (n + 1)}

theorem sliceNeZero (logDetEqMax : SpaceIsOpenCondition_5) (hU : U.MvPolynomialEvalCondition) : ∀ᵐ a : Space (n + 1), (U.slice a).Δ ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := evalNeZero hU.1
  have hd : Differentiable ℂ fun a : Space (n + 1) => MvPolynomial.eval (evalDistinctEqComapSubmodule a (Fin.tail ξ)) U.Δ :=
    (differentiableGtMvPolynomial U.Δ).comp (differentiableGt_4 _)
  have h0 := (logDetEqMax (n + 1) univ _ isOpen_univ isPreconnected_univ hd.differentiableOn
    ⟨Pi.single 0 (ξ 0), mem_univ _, by rwa [singleIdentity_65]⟩).2.1
  refine measure_mono_null (fun a ha => ?_) h0
  have ha' : (U.slice a).Δ = 0 := not_not.1 ha
  refine ⟨mem_univ _, ?_⟩
  rw [← mvPolynomialIdentity_41, ha', map_zero]

theorem sliceInProof_5 (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).MvPolynomialEvalCondition := by
  obtain ⟨hp, -, -, hloc, -⟩ := sh _ X U hU
  have hsub : (U.slice a).Ω ⊆ U.Ω := fun x hx => hx.1
  have hg : Continuous (evalDistinctEqComapSubmodule a) := (differentiableInProof_3 a).continuous
  refine continuousDomRestrict ha (fun x hx => ?_) ?_ fun z hz => ?_
  · rw [mvPolynomialIdentity_41, ((sliceIff U a x).1 hx).2]
    exact hU.2.1 x hx.1
  · exact continuousOn_pi.2 fun i => (continuousOn_pi.1 hp i.succ).mono hsub
  · rw [mvPolynomialIdentity_41] at hz
    obtain ⟨r, hr, σ, -, hσ, hb⟩ := ballMembership sh hU hz
    refine ⟨Fin U.asIdealEqP, inferInstance, evalDistinctEqComapSubmodule a ⁻¹' ball (evalDistinctEqComapSubmodule a z) r, fun i => σ i ∘ evalDistinctEqComapSubmodule a,
      isOpen_ball.preimage hg, mem_ball_self hr, fun i => sliceInProof_7 U a (hσ i), fun i ζ hζ => ?_,
      fun ζ hζ => ?_⟩
    · filter_upwards [nhdsWithin_mono _ hsub (hloc _ _ (hσ i) _ hζ), self_mem_nhdsWithin] with x hx hx'
      rw [Function.comp_apply, ((sliceIff U a x).1 hx').2, hx]
    · rw [sliceEqCons]
      exact hb _ hζ

theorem sliceIdentity_2 (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).asIdealEqP = U.asIdealEqP := by
  obtain ⟨z, hz⟩ := evalNeZero ha
  rw [← (sh _ X _ (sliceInProof_5 sh hU ha)).2.1 z hz, sliceEqCons]
  exact (sh _ X U hU).2.1 _ (by rwa [mvPolynomialIdentity_41] at hz)

end SliceDifferentiableOnTheory

end Arithmetic.MilnorWood.BranchedCoverAnalysis
