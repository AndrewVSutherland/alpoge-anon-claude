import P.MilnorWoodMethod.CoverReprojections.ClosureInclusion
import P.MilnorWoodMethod.CoverReprojections.NormLeRange

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace IsPreconnectedClosedIffInterUnionTheory
variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ} {π : X' → X}

private theorem monoInProof_26 (h : U.CoeffCondition_4 V J) (hπ : U.ChartMvPolynomialChartAtSourceData π d) : V.ChartMvPolynomialChartAtSourceData π d :=
  ⟨hπ.1.mono (sepSubsetSubset h), fun x hx => hπ.2 x (sepSubsetSubset h hx)⟩

private theorem mvPolynomialEvalXGt_3 (h : U.CoeffCondition_4 V J) (j : Fin n) : V.MvPolynomialEvalCondition_3 fun x => U.p x j := by
  have := h.2.2.2.1 _ (mvPolynomialGt_3 (U := U) (MvPolynomial.X j))
  simpa only [MvPolynomial.eval_X] using this

theorem pullIff (sh : FderivMvPolynomialCondition) (co : ContinuousSurjectiveCondition) (hU : U.MvPolynomialEvalCondition) (h : U.CoeffCondition_4 V J) (hπ : U.ChartMvPolynomialChartAtSourceData π d)
    (f : X' → ℂ) : ((aevalEqRange U V).pull π).OpensDifferentiableAtToMulData f ↔ (V.pull π).OpensDifferentiableAtToMulData f := by
  have hV := monoInProof_26 h hπ
  have hc : ContinuousOn π (π ⁻¹' V.Ω) := hV.1.continuousOn
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (sepSubsetSubset h)
  constructor
  · intro hf
    have hl : ArithmeticCondition_576 (aevalEqRange (U.pull π) (V.pull π)) := by
      refine memBallSelfMemMap sh (co n X X' U π d hU hπ).1 hs fun z hz => ?_
      have hz' : ContinuousWithinAt π (π ⁻¹' U.Ω) z := hπ.1.continuousOn z (hs hz)
      exact hz'.tendsto_nhdsWithin (fun _ hy => hy) (arithmeticMem_3 sh hU h hz)
    exact memNhdsTendsto hl rfl (fun j => pullInProof_3 hc (mvPolynomialEvalXGt_3 h j).1) hf
  · intro hf
    exact memNhdsTendsto (memBallSelf sh (co n X X' V π d h.1 hV).1) rfl
      (fun j => pullInProof_3 (W := aevalEqRange U V) hc (subsetMulInvEqIffEqMulGt h j)) hf

theorem pullInProof_5 (sh : FderivMvPolynomialCondition) (co : ContinuousSurjectiveCondition) (hU : U.MvPolynomialEvalCondition) (h : U.CoeffCondition_4 V J) (hπ : U.ChartMvPolynomialChartAtSourceData π d)
    {f : X' → ℂ} (hf : (U.pull π).MvPolynomialEvalCondition_3 f) : (V.pull π).MvPolynomialEvalCondition_3 f := by
  have hV := monoInProof_26 h hπ
  have hs : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono (sepSubsetSubset h)
  have hm := (co n X X' V π d h.1 hV).2.2.2.1
  refine elimMvPolynomial_3 hs (fun z hz => hU.2.1 _ (hs hz)) (fun j => hm _ (mvPolynomialEvalXGt_3 h j))
    (hm _ (h.2.2.2.1 _ (mvPolynomialGt_17 hU.2.1))) hf ((pullIff sh co hU h hπ f).1 ?_)
  exact arithmeticInProof_109 hs hf.1

end IsPreconnectedClosedIffInterUnionTheory

theorem monoPullIff : ArithmeticCondition_408 := by
  intro _ logDetEqMax sh co _ n X _ U V J hU h
  have hd := closureInclusion_2 sh hU h
  refine ⟨⟨h.1, h.2.1, ?_⟩, hd, fun X' _ π d hπ => ⟨IsPreconnectedClosedIffInterUnionTheory.monoInProof_26 h hπ,
    IsPreconnectedClosedIffInterUnionTheory.closureInclusion_4 hπ.1 hd, IsPreconnectedClosedIffInterUnionTheory.pullIff sh co hU.1 h hπ,
    fun _ hf => IsPreconnectedClosedIffInterUnionTheory.pullInProof_5 sh co hU.1 h hπ hf⟩⟩
  obtain ⟨x, hx⟩ := h.2.1
  obtain ⟨g, hg, mvPowerSeriesPderiv, -⟩ := h.2.2.1
  rw [mvPowerSeriesPderiv] at hx ⊢
  exact IsPreconnectedClosedIffInterUnionTheory.isPreconnectedDistinct_2 logDetEqMax sh hU hg.1 ⟨x, hx⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis
