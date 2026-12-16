import P.MilnorWoodMethod.CoverReprojections.ArithmeticCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.MeasurableSetMeasurableSetTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ}

theorem spaceNeZero (sh : FderivMvPolynomialCondition) (measureInProof_2 : TopologicalSpaceT2SpaceCondition) (hU : U.MvPolynomialEvalCondition) (h : U.CoeffCondition_4 V J) :
    ∃ N : ℕ → Set X, (∀ k, IsOpen (N k)) ∧ V.Ω ⊆ ⋃ k, N k ∧ ∀ k, ∃ O σ, U.IsOpenDifferentiableOnCondition O σ ∧ MapsTo σ O V.Ω ∧
      InjOn (V.p ∘ σ) O ∧ N k ∩ U.Ω ⊆ σ '' O := by
  have hs := sepSubsetSubset h
  have key : ∀ x ∈ V.Ω, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∃ O σ, U.IsOpenDifferentiableOnCondition O σ ∧ MapsTo σ O V.Ω ∧
      InjOn (V.p ∘ σ) O ∧ N ∩ U.Ω ⊆ σ '' O := by
    intro x hx
    obtain ⟨O', τ, -, -, hτ⟩ := memBallSelf sh h.1 x hx
    have hV := arithmeticMem_3 sh hU h hx
    have hA : {y ∈ V.Ω | τ (V.p y) = y} ∈ 𝓝[U.Ω] x := by
      refine inter_mem hV ?_
      rw [nhdsWithin_restrict'' _ hV, inter_eq_right.2 hs]
      exact hτ
    obtain ⟨r, hr, σ, hσ, e⟩ := ballEqX sh hU (hs hx)
    have hm : σ ⁻¹' {y ∈ V.Ω | τ (V.p y) = y} ∈ 𝓝 (U.p x) := by
      rw [← mem_map, leAntisymmTendstoEq sh hU hσ (mem_ball_self hr), e]
      exact hA
    obtain ⟨O, hO, hOo, hxO⟩ := _root_.mem_nhds_iff.1 (inter_mem hm (ball_mem_nhds _ hr))
    have hValuationLeOneIffIdentity := hOMono hσ hOo fun ξ hξ => (hO hξ).2
    have himImpl : σ '' O ∈ 𝓝[U.Ω] x := by
      rw [← e, ← leAntisymmTendstoEq sh hU hValuationLeOneIffIdentity hxO]
      exact image_mem_map (hOo.mem_nhds hxO)
    obtain ⟨N, hN, hxNImpl, hsub⟩ := mem_nhdsWithin.1 himImpl
    refine ⟨N, hN, hxNImpl, O, σ, hValuationLeOneIffIdentity, fun ξ hξ => (hO hξ).1.1, fun ξ hξ ζ hζ hp => ?_, hsub⟩
    have : σ ξ = σ ζ := by rw [← (hO hξ).1.2, ← (hO hζ).1.2]; exact congrArg τ hp
    rw [← (hValuationLeOneIffIdentity.2.2 ξ hξ).2, ← (hValuationLeOneIffIdentity.2.2 ζ hζ).2, this]
  choose N hN hxNImpl hO using key
  have := (measureInProof_2 n X V h.1).1.2.1
  obtain ⟨s, hscImpl, hcov⟩ := TopologicalSpace.countable_cover_nhds (f := fun x : V.Ω => Subtype.val ⁻¹' N x x.2)
    fun x => ((hN x x.2).preimage continuous_subtype_val).mem_nhds (hxNImpl x x.2)
  have hmem : ∀ x : V.Ω, ∃ y ∈ s, x.1 ∈ N y y.2 := fun x => by simpa using hcov.ge (mem_univ x)
  obtain ⟨x₀, hx₀⟩ := h.2.1
  obtain ⟨c, hc⟩ := hscImpl.exists_eq_range ((hmem ⟨x₀, hx₀⟩).imp fun y hy => hy.1)
  refine ⟨fun k => N (c k) (c k).2, fun k => hN _ _, fun x hx => ?_, fun k => hO _ _⟩
  obtain ⟨y, hy, hxy⟩ := hmem ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := hc.subset hy
  exact mem_iUnion.2 ⟨k, hxy⟩

theorem sumIdentity_245 (measureInProof_2 : TopologicalSpaceT2SpaceCondition) [MeasurableSpace X] [BorelSpace X] (hU : U.MvPolynomialEvalCondition) {g : ℕ → X → ℝ≥0∞}
    (hg : ∀ k, Measurable (U.Ω.domRestrict (g k))) : U.eNNRealLeMetric (fun x => ∑' k, g k x) = ∑' k, U.eNNRealLeMetric (g k) := by
  obtain ⟨μ, -, -, hμ⟩ := (measureInProof_2 n X U hU).1.2.2.2
  rw [(hμ (fun x => ∑' k, g k x) (Measurable.tsum hg)).2]
  simp only [fun k => (hμ _ (hg k)).2]
  exact lintegral_tsum fun k => (hg k).aemeasurable

theorem measurableDomRestrict [MeasurableSpace X] [BorelSpace X] {A S : Set X} {F : X → ℝ≥0∞}
    (hS : MeasurableSet S) (hF : ContinuousOn F (S ∩ A)) : Measurable (A.domRestrict (S.indicator F)) := by
  classical
  have hc : ContinuousOn (fun x : A => F x) (Subtype.val ⁻¹' S) :=
    hF.comp continuous_subtype_val.continuousOn fun x hx => ⟨hx, x.2⟩
  have := hc.measurable_piecewise (g := fun _ => 0) continuousOn_const (measurable_subtype_coe hS)
  convert this using 1
  ext x
  simp [indicator, piecewise]

end Arithmetic.MilnorWood.BranchedCoverAnalysis.MeasurableSetMeasurableSetTheory
