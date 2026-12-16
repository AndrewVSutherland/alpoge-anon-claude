import P.MilnorWoodMethod.CoverReprojections.CoeffConditionDistinct

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace TopologicalSpaceMetricTheory
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ}

theorem indepCoord (sh : FderivMvPolynomialCondition) (hU : U.IsConnectedCondition) : U.Indep (fun i x => U.p x i) fun _ => 1 := by
  intro Q hQ
  obtain ⟨ξ, hξ⟩ := evalNeZero (mul_ne_zero hU.1.1 hQ)
  rw [map_mul] at hξ
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hcard := (sh n X U hU.1).2.1
  have hpos : 0 < (U.detLogIff ξ).ncard := by
    rw [hcard ξ (left_ne_zero_of_mul hξ), ← hcard _ (hU.1.2.1 x₀ hx₀)]
    exact (ncard_pos (hU.1.2.2.2 _)).2 ⟨x₀, hx₀, rfl⟩
  obtain ⟨x, hx, hp⟩ := nonempty_of_ncard_ne_zero hpos.ne'
  refine ⟨x, hx, one_ne_zero, ?_⟩
  simp only [div_one]
  exact (show U.p x = ξ from hp) ▸ right_ne_zero_of_mul hξ

theorem coeffCondition_95 (h : U.CoeffCondition_4 V J) (hp : V.p = U.p) : U.CoeffCondition_4 V 1 := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, cGt_2 1, fun _ _ => one_ne_zero, fun O σ hσ ξ hξ _ => ?_⟩
  have : V.p ∘ σ =ᶠ[𝓝 ξ] id := by
    filter_upwards [hσ.1.mem_nhds hξ] with ζ hζ
    rw [hp]
    exact (hσ.2.2 ζ hζ).2
  rw [this.fderiv_eq, fderiv_id]
  exact LinearMap.det_id

end TopologicalSpaceMetricTheory

theorem subalgebraBallMvPolynomial : AlgebraicCondition := by
  intro k sh finsuppAntidiagIffDegree al pa n X _ U g hU hg g₀
  refine ⟨?_, fun f h hf hh hi => ?_⟩
  · obtain ⟨V, J, hV, hp, hNeInProof⟩ := TopologicalSpaceMetricTheory.coeffConditionDistinct k.subalgebraBall sh finsuppAntidiagIffDegree al pa hU hg g₀
      (fun i => by simpa only [MvPolynomial.eval_X] using mvPolynomialGt_3 (U := U) (MvPolynomial.X i))
      (cGt_2 1) (TopologicalSpaceMetricTheory.indepCoord sh hU)
    have hp' : V.p = U.p := by simpa only [div_one] using hp
    exact ⟨V, TopologicalSpaceMetricTheory.coeffCondition_95 hV hp', hp', fun x hx => (hNeInProof x hx).1⟩
  · obtain ⟨V, J, hV, hp, hNeInProof⟩ := TopologicalSpaceMetricTheory.coeffConditionDistinct k.subalgebraBall sh finsuppAntidiagIffDegree al pa hU hg g₀ hf hh hi
    exact ⟨V, J, hV, fun x hx => ⟨(hNeInProof x hx).1, (hNeInProof x hx).2, fun i => by rw [hp]⟩⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis
