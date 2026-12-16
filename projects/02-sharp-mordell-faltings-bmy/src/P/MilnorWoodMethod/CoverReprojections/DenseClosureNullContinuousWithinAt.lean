import P.MilnorWoodMethod.CoverReprojections.ArithmeticCondition
import P.MilnorWoodMethod.BranchedCoverFunctions.BijOnIsOpenImage
import P.MilnorWoodMethod.CoverReprojections.IntegralBound

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.RemContinuousWithinAtTheory
open Hyperbolic (Space detIdentity)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ}

structure DenseClosureNullContinuousWithinAt (Y Z : SpaceMvPolynomialIsCoveringMapOnData X n) (J : X → ℂ) : Prop where
  left : Y.MvPolynomialEvalCondition
  right : Z.MvPolynomialEvalCondition
  hMem_17 : ∃ h, Y.OpensDifferentiableAtToMulData h ∧ Z.Ω = {x ∈ Y.Ω | h x ≠ 0}
  dense : Y.Ω ⊆ closure Z.Ω
  null : volume (Y.p '' (Y.Ω \ Z.Ω)) = 0
  pullIff : ∀ f, (aevalEqRange Y Z).OpensDifferentiableAtToMulData f ↔ Z.OpensDifferentiableAtToMulData f
  continuousWithinAtInter : Z.OpensDifferentiableAtToMulData J
  matrixNeZero_8 : ∀ x ∈ Z.Ω, J x ≠ 0
  matrixEqRange : ∀ g : X → ℝ≥0∞, ContinuousOn g Z.Ω → Z.eNNRealLeMetric g = Y.eNNRealLeMetric fun x => ‖J x‖ₑ ^ 2 * g x

theorem continuousOnGtSum {π : X' → X} {A : Set X} (hπ : IsCoveringMapOn π A)
    (hf : ∀ x ∈ A, (π ⁻¹' {x}).Finite) {g : X' → ℝ≥0∞} (hg : ContinuousOn g (π ⁻¹' A)) :
    ContinuousOn (fun x => ∑' z : π ⁻¹' {x}, g z) A := by
  intro b hb
  obtain ⟨O, σ, hbO, hσ, -⟩ := xIdentity_42 hπ hb
  have : Fintype (π ⁻¹' {b}) := (hf b hb).fintype
  have hc : ContinuousOn (fun y => ∑ i, g (σ i y)) (A ∩ O) := continuousOn_finsetSum _ fun i _ =>
    hg.comp ((hσ.continuousOn i).mono inter_subset_right) fun y hy => by
      rw [mem_preimage, hσ.bIdentity_4 i hy.2]
      exact hy.1
  rw [← continuousWithinAt_inter (hσ.isOpen.mem_nhds hbO)]
  exact hc.congr (fun y hy => sumIdentity_124 (hσ.bijOn y hy.2) g) b ⟨hb, hbO⟩

theorem pullInProof_12 (sh : FderivMvPolynomialCondition) (co : ContinuousSurjectiveCondition) (ch : TopologicalSpaceCoeffCondition_3) (cm : TopologicalSpaceCoeffCondition_5) {U V : SpaceMvPolynomialIsCoveringMapOnData X n}
    {J : X → ℂ} {π : X' → X} (hU : U.IsConnectedCondition) (h : U.CoeffCondition_4 V J) (hπ : U.ChartMvPolynomialChartAtSourceData π d) :
    DenseClosureNullContinuousWithinAt (U.pull π) (V.pull π) (J ∘ π) := by
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  obtain ⟨hπ', hd, hh, -⟩ := hc X' π d hπ
  obtain ⟨hU₁, -, hU₃, -, -, -, -, hContinuousWithinAtInter, -⟩ := co n X X' U π d hU.1 hπ
  obtain ⟨hV₁, -, hV₃, -, -, -, -, hContinuousWithinAtInter_2, -⟩ := co n X X' V π d hV.1 hπ'
  refine ⟨hU₁, hV₁, ?_, hd, ?_, hh, hV₃ J h.2.2.2.2.1.1, fun z hz => h.2.2.2.2.2.1 _ hz, fun g hg => ?_⟩
  · obtain ⟨u, hu, mvPowerSeriesPderiv, -⟩ := h.2.2.1
    exact ⟨u ∘ π, hU₃ u hu.1, congrArg (preimage π) mvPowerSeriesPderiv⟩
  · refine measure_mono_null ?_ (volumeEqZero_2 sh hU h)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨π z, hz, rfl⟩
  · rw [hContinuousWithinAtInter_2, hContinuousWithinAtInter, cm n X U V J hU h _
      (continuousOnGtSum hπ'.1 (fun x hx => finite_of_encard_eq_coe (hπ'.2 x hx)) hg)]
    congr 1
    funext x
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [Function.comp_apply, show π z = x from z.2]

namespace DenseClosureNullContinuousWithinAt
variable {Y Z : SpaceMvPolynomialIsCoveringMapOnData X n} {J f g : X → ℂ}

theorem valuationCondition_3 (h : DenseClosureNullContinuousWithinAt Y Z J) : Z.Ω ⊆ Y.Ω := by
  obtain ⟨u, -, hu⟩ := h.hMem_17
  exact hu ▸ sep_subset _ _

theorem differentiableAtGtTop (h : DenseClosureNullContinuousWithinAt Y Z J) (hf : Y.OpensDifferentiableAtToMulData f) : Z.OpensDifferentiableAtToMulData f := (h.pullIff f).1 (arithmeticInProof_109 h.valuationCondition_3 hf)

theorem aEqZero (sh : FderivMvPolynomialCondition) (h : DenseClosureNullContinuousWithinAt Y Z J) (hf : Y.OpensDifferentiableAtToMulData f) (h₀ : ∀ x ∉ Y.Ω, f x = 0)
    (hz : ∀ x ∈ Z.Ω, f x = 0) : f = 0 := by
  funext x
  by_cases hx : x ∈ Y.Ω
  · have hc : ContinuousWithinAt f Z.Ω x := ((sh n X Y h.left).2.2.2.2.2.1 f hf x hx).mono h.valuationCondition_3
    have hm := hc.mem_closure (h.dense hx) (t := {0}) hz
    simpa using hm
  · exact h₀ x hx

end DenseClosureNullContinuousWithinAt

theorem dimIdentity_11 {X : Type} {A B : Set (X → ℂ)} (u : X → ℂ) (hA : (Submodule.span ℂ A : Set (X → ℂ)) = A)
    (hB : (fun g => g * u) '' A = B) (hi : ∀ g ∈ A, g * u = 0 → g = 0) : dim B = dim A := by
  have hm : Submodule.span ℂ B = LinearMap.range ((LinearMap.mulRight ℂ u).domRestrict (Submodule.span ℂ A)) := by
    rw [LinearMap.range_domRestrict, Submodule.map_span, ← hB]
    rfl
  rw [dim, hm]
  refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun g hg => Subtype.ext (hi g.1 ?_ hg))
  exact hA.subset g.2

end Arithmetic.MilnorWood.BranchedCoverAnalysis.RemContinuousWithinAtTheory
