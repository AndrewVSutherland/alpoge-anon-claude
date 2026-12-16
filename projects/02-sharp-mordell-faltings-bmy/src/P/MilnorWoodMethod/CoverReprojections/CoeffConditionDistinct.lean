import P.MilnorWoodMethod.CoverReprojections.HasFDerivAtIdentity
import P.MilnorWoodMethod.CoverReprojections.MatrixNeSubmodule
import P.MilnorWoodMethod.CoverReprojections.ExistsEtaleChart
import P.MilnorWoodMethod.CoverReprojections.MvPolynomialEval

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.TopologicalSpaceMetricTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f : Fin n → X → ℂ} {g h : X → ℂ}

private theorem mulNeZero_15 (sh : FderivMvPolynomialCondition) (hU : U.IsConnectedCondition) (hg : U.MvPolynomialEvalCondition_3 g) (hh : U.MvPolynomialEvalCondition_3 h)
    (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (h₀ : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ U.Ω, g x * h x ≠ 0 :=
  (existsHcontContinuousOnIff sh hU hg.1 hh.1 g₀ h₀).imp fun _ hx => ⟨hx.1, mul_ne_zero hx.2.1 hx.2.2⟩

theorem coeffConditionDistinct (hl : Hyperbolic.SpaceIsOpenCondition) (sh : FderivMvPolynomialCondition) (finsuppAntidiagIffDegree : TopologicalSpaceMvPolynomial) (al : AlgebraicImpl)
    (pa : TopologicalSpaceFderivCondition) (hU : U.IsConnectedCondition) (hg : U.MvPolynomialEvalCondition_3 g) (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hf : ∀ i, U.MvPolynomialEvalCondition_3 (f i))
    (hh : U.MvPolynomialEvalCondition_3 h) (hi : U.Indep f h) :
    ∃ V J, U.CoeffCondition_4 V J ∧ (V.p = fun x i => f i x / h x) ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 := by
  obtain ⟨K, hK, hdetImpl⟩ := hasFDerivAtIdentity_3 pa hU.1 hf hh
  obtain ⟨valuationSubringRatFunc_4, σ₀, hValuationGt, mvPolynomialInProof_1018, stepCondition_30, hh₀, hd₀⟩ := matrixNeSubmodule sh al hU hf hh hi
  have K₀ : ∃ x ∈ U.Ω, K x ≠ 0 :=
    ⟨σ₀ mvPolynomialInProof_1018, (hValuationGt.2.2 _ stepCondition_30).1, fun e => hd₀ (by rw [hdetImpl valuationSubringRatFunc_4 σ₀ hValuationGt mvPolynomialInProof_1018 stepCondition_30 hh₀, e, zero_mul])⟩
  have hH : U.MvPolynomialEvalCondition_3 fun x => h x * (g x * K x) := mulGt_5 hh (mulGt_5 hg hK)
  have H₀ : ∃ x ∈ U.Ω, h x * (g x * K x) ≠ 0 := mulNeZero_15 sh hU hh (mulGt_5 hg hK)
    ⟨σ₀ mvPolynomialInProof_1018, (hValuationGt.2.2 _ stepCondition_30).1, hh₀⟩ (mulNeZero_15 sh hU hg hK g₀ K₀)
  obtain ⟨D, C, M, hD, hc⟩ := existsMvPolynomial_11 al hU hf hh hi hH H₀
  obtain ⟨N, G, hG, logSc⟩ := mvPolynomialGt_29 hf hh D
  have G₀ : ∃ x ∈ U.Ω, G x ≠ 0 := by
    obtain ⟨x, hx, h₁, h₂⟩ := hi D hD
    exact ⟨x, hx, by rw [logSc x hx h₁]; exact mul_ne_zero (pow_ne_zero _ h₁) h₂⟩
  let V : SpaceMvPolynomialIsCoveringMapOnData X n := ⟨{x ∈ U.Ω | h x * (g x * K x) * G x ≠ 0}, fun x i => f i x / h x, D⟩
  have mvPowerSeriesPderiv : V.Ω = {x ∈ U.Ω | h x * (g x * K x) ≠ 0 ∧ MvPolynomial.eval (V.p x) V.Δ ≠ 0} := by
    refine Set.ext fun x => and_congr_right fun hx => mul_ne_zero_iff.trans (and_congr_right fun h₁ => ?_)
    rw [logSc x hx (left_ne_zero_of_mul h₁), mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (left_ne_zero_of_mul h₁))]
  have hHImpl : ∀ x ∈ V.Ω, h x * (g x * K x) ≠ 0 := fun x hx => left_ne_zero_of_mul hx.2
  have hh' : ∀ x ∈ V.Ω, h x ≠ 0 := fun x hx => left_ne_zero_of_mul (hHImpl x hx)
  have hK' : ∀ x ∈ V.Ω, K x ≠ 0 := fun x hx => right_ne_zero_of_mul (right_ne_zero_of_mul (hHImpl x hx))
  have hJImpl : ∀ x ∈ V.Ω, K x * (h x)⁻¹ ^ (2 * n) ≠ 0 := fun x hx =>
    mul_ne_zero (hK' x hx) (pow_ne_zero _ (inv_ne_zero (hh' x hx)))
  have hs : V.Ω ⊆ U.Ω := fun x hx => hx.1
  have hE : IsIntegralAlgebraMapCondition U V :=
    { subset := hs
      mem_nhdsWithin := fun x hx => interMemSelfMemNhdsWithinMem sh hU.1 (mulGt_5 hH hG).1 hx.1 hx.2
      hGt_7 := fun i => arithmeticOrder_3 (hfMulApply (arithmeticInProof_109 hs (hf i).1) (arithmeticGt_2 (arithmeticInProof_109 hs hh.1) hh'))
        fun x _ => (div_eq_mul_inv _ _).symm
      det_ne_zero := fun O σ hσ ξ hξ hx => (hdetImpl O σ hσ ξ hξ (hh' _ hx)).trans_ne (hJImpl _ hx) }
  have hC : ∀ x ∈ V.Ω, ValuationFrameCondition U (fun x => h x * (g x * K x)) V.Δ C M (V.p x) x := fun x hx =>
    hc x hx.1 (hh' x hx) (hHImpl x hx)
  have hcont : ∀ u, U.MvPolynomialEvalCondition_3 u → ContinuousOn u U.Ω := fun u hu => (sh n X U hU.1).2.2.2.2.2.1 u hu.1
  have hV : V.MvPolynomialEvalCondition := mvPolynomialEval_23 sh hU.1 hH.1 hD mvPowerSeriesPderiv
    (fun x hx h₁ => continuousWithinAt_pi.2 fun i =>
      (hcont _ (hf i) x hx).div (hcont _ hh x hx) (left_ne_zero_of_mul h₁))
    (hE.isLocalHomeomorphDomRestrict hl sh hU.1) hC
  have hmodImpl : ∀ u, U.MvPolynomialEvalCondition_3 u → V.MvPolynomialEvalCondition_3 u := fun u hu => elimMvPolynomial_3 hs
    (fun x hx => hU.1.2.1 x hx.1)
    (fun j => totalDegreeZeroLe (a := 1) (hE.mvPolynomialGt_15 sh hU.1 j) fun x hx => by
      rw [pow_one]; exact (hC x hx).1 j)
    (totalDegreeZeroLe (a := 1) (hE.differentiableAtGtTop sh hU.1 (mvPolynomialGt_17 hU.1.2.1).1) fun x hx => by
      rw [pow_one]; exact (hC x hx).2.1) hu (hE.differentiableAtGtTop sh hU.1 hu.1)
  refine ⟨V, fun x => K x * (h x)⁻¹ ^ (2 * n), ⟨hV, mulNeZero_15 sh hU hH hG H₀ G₀,
    ⟨_, mulGt_5 hH hG, rfl, fun i => ⟨fun x => f i x * (g x * K x * G x),
      mulGt_5 (hf i) (mulGt_5 (mulGt_5 hg hK) hG), fun x hx => ?_⟩⟩, hmodImpl,
    mulGt_5 (hmodImpl K hK) (powGt_4 ((finsuppAntidiagIffDegree n X V hV).2.2.2.2.1 h (hmodImpl h hh) hh') _), hJImpl,
    fun O σ hσ ξ hξ hx => hdetImpl O σ hσ ξ hξ (hh' _ hx)⟩, rfl,
    fun x hx => ⟨left_ne_zero_of_mul (right_ne_zero_of_mul (hHImpl x hx)), hh' x hx⟩⟩
  change f i x / h x * (h x * (g x * K x) * G x) = f i x * (g x * K x * G x)
  rw [mul_assoc (h x), ← mul_assoc, div_mul_cancel₀ _ (hh' x hx)]

end Arithmetic.MilnorWood.BranchedCoverAnalysis.TopologicalSpaceMetricTheory
