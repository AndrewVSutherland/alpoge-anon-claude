import P.MilnorWoodMethod.BranchedCoverFunctions.ValueNonneg

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace MetricSumSubIndexTheory

theorem horderInProof (finsuppAntidiagIffDegree : TopologicalSpaceMvPolynomial) (en : TopologicalSpaceCondition_6) (el : TopologicalSpaceDifferentiableOn) {X : Type} [TopologicalSpace X]
    {C : SpaceMvPolynomialIsCoveringMapOnData X 1} (hC : C.MvPolynomialEvalCondition) {φ : X → ℝ} (hφ : C.ContinuousOnClosedBallCondition φ) : C.SpaceMvPolynomialCondition_2 φ (C.transcendentalEqFinrank φ) := by
  obtain ⟨k, β, e, σ, r, hE⟩ := en X C hC
  obtain ⟨-, -, -, horder, hdegImpl, -⟩ := el X C k β e σ r hC hE
  choose a ha using fun i => horder φ i hφ
  have h := hdegImpl φ a ((finsuppAntidiagIffDegree 1 X C hC).2.2.2.2.2.2.2.2 φ hφ).1 ha
  rwa [finrankEqMul hC.1 h]

end MetricSumSubIndexTheory

open MetricSumSubIndexTheory in
theorem mvPolynomialEval_25 : ArithmeticCondition_589 := by
  intro sh _ finsuppAntidiagIffDegree en el X _ C hC
  refine ⟨fun _ _ => finrankEqMul hC.1, finrankEqMul hC.1 (spaceIdentityLog sh hC), fun f hf h₀ => ?_, fun B hB => ?_,
    fun φ hφ => ?_⟩
  · obtain ⟨ξ, hξ⟩ := evalNeZero hC.1
    have hAevalIffEval : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := by
      rwa [show (fun _ : Fin 1 => ξ 0) = ξ from funext fun i => congrArg ξ (Subsingleton.elim _ _)]
    exact finrankEqMul hC.1 (logIdentity_60 sh finsuppAntidiagIffDegree hC hf hAevalIffEval fun x hx => h₀ x hx.1).1
  · exact valueNonneg_263 sh finsuppAntidiagIffDegree hC hB (horderInProof finsuppAntidiagIffDegree en el hC (Submodule.subset_span hB))
  · have h := horderInProof finsuppAntidiagIffDegree en el hC hφ
    refine ⟨h, fun c => finrankEqMul hC.1 (smulApplySmulEqMul_7 hC c h), fun ψ hψ => ?_, fun X' _ π d hπ =>
      finrankEqMul (C := C.pull π) hC.1 (pullInProof_6 hC h hπ)⟩
    have h' := horderInProof finsuppAntidiagIffDegree en el hC hψ
    exact ⟨finrankEqMul hC.1 (hTUnion hC h h'), fun ⟨_, hc⟩ =>
      unionSpaceIdentityLe sh hC h h' finite_empty fun _ _ x hx => hc x hx.1⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis
