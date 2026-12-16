import P.MilnorWoodMethod.BranchedCoverFunctions.ProdEqMvPolynomial
import P.MilnorWoodMethod.BranchedCoverFunctions.DetEqSym

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

theorem ballMembershipLinearMap : ArithmeticCondition_163 := by
  intro topEquivFin sh n μ X _ U A ξ hU hξ hA
  obtain ⟨r, hr, σ, -, hσ, hbij⟩ := ballMembership sh hU hξ
  obtain ⟨l, hl⟩ := ConstSmulLeftCardSymEqChooseTheory.detEqSym n μ ξ
  refine ⟨LinearMap.pi fun k => LinearMap.proj (finProdFinEquiv.symm k).2 ∘ₗ l ∘ₗ
    LinearMap.funLeft ℂ ℂ (σ (finProdFinEquiv.symm k).1) ∘ₗ A.subtype, fun f hf => ?_⟩
  have h (i : Fin U.asIdealEqP) : ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ‖f.1 (σ i ζ)‖ ≤ C * ‖ζ - ξ‖ ^ μ := by
    refine hl (f.1 ∘ σ i) (((topEquivFin.subalgebraBall n _ isOpen_ball).1 _ (hA f.1 f.2 _ _ (hσ i))).1 ξ (mem_ball_self hr))
      (funext fun j => ?_)
    have := congrFun hf (finProdFinEquiv (i, j))
    rw [LinearMap.pi_apply, Equiv.symm_apply_apply] at this
    exact this
  choose C hC using h
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨B, ?_⟩
  filter_upwards [eventually_all.2 hC, ball_mem_nhds ξ hr] with ζ hζ hb x hx
  obtain ⟨i, -, rfl⟩ := (hbij ζ hb).surjOn hx
  exact (hζ i).trans (mul_le_mul_of_nonneg_right (hB ⟨i, rfl⟩) (by positivity))

end Arithmetic.MilnorWood.BranchedCoverAnalysis
