import P.MilnorWoodMethod.BranchedCoverFunctions.ContinuousOn

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.SurjOnNhdsWithinEqMapSubtypeCoeTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}

private theorem xIdentity_228 (hU : U.MvPolynomialEvalCondition) {O : Set (Space n)} {σ : Space n → X}
    (h : U.IsOpenDifferentiableOnCondition O σ) {ξ : Space n} (hξ : ξ ∈ O) : ∀ᶠ x in 𝓝[U.Ω] (σ ξ), U.p x ∈ O ∧ σ (U.p x) = x := by
  refine Eventually.and ?_ (xIdentity_80 hU h hξ)
  exact (continuousOnInProof hU _ (h.2.2 ξ hξ).1).eventually (h.1.mem_nhds ((h.2.2 ξ hξ).2.symm ▸ hξ))

private theorem valueNeZero_606 (hU : U.MvPolynomialEvalCondition) {O : Set (Space n)} {σ : Space n → X}
    (h : U.IsOpenDifferentiableOnCondition O σ) {ξ : Space n} (hξ : ξ ∈ O) {f : X → ℂ} (hx : σ ξ ∈ closure {x ∈ U.Ω | f x ≠ 0}) :
    ∃ ζ ∈ O, (f ∘ σ) ζ ≠ 0 := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨y, hy, hy'⟩ := (((xIdentity_228 hU h hξ).filter_mono
    (nhdsWithin_mono _ (sep_subset _ fun x => f x ≠ 0))).and self_mem_nhdsWithin).exists
  exact ⟨U.p y, hy.1, by rw [Function.comp_apply, hy.2]; exact hy'.2⟩

theorem closureInclusion_3 (logDetEqMax : SpaceIsOpenCondition_5) (hU : U.MvPolynomialEvalCondition) (hc : IsPreconnected U.Ω) {f : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f)
    (hNeInProof : ∃ x ∈ U.Ω, f x ≠ 0) : U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0} := by
  have := isPreconnected_iff_preconnectedSpace.1 hc
  obtain ⟨x₀, hx₀⟩ := hNeInProof
  have hopen : IsOpen (Subtype.val ⁻¹' closure {x ∈ U.Ω | f x ≠ 0} : Set U.Ω) := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨r, hr, σ, -, hσ, -⟩ := ballMembership_3 hU (hU.2.1 x x.2)
    obtain ⟨hs, e⟩ := hσ ⟨x, x.2, rfl⟩
    have hm := mem_ball_self (x := U.p x) hr
    have hd := (logDetEqMax n _ _ isOpen_ball (convex_ball _ _).isPreconnected (hf _ _ hs)
      (valueNeZero_606 hU hs hm (by rw [e]; exact hx))).1
    have logHeightLeFinrank := xIdentity_228 hU hs hm
    rw [e, nhdsWithin_eq_map_subtype_coe x.2] at logHeightLeFinrank
    filter_upwards [mem_map.1 logHeightLeFinrank] with y hy
    have h := ((hs.2.1 _ hy.1).mono (sep_subset _ _)).mem_closure (hd hy.1)
      (t := {x ∈ U.Ω | f x ≠ 0}) fun ζ hζ => ⟨(hs.2.2 ζ hζ.1).1, hζ.2⟩
    rwa [hy.2] at h
  have h := IsClopen.eq_univ ⟨isClosed_closure.preimage continuous_subtype_val, hopen⟩
    ⟨⟨x₀, hx₀.1⟩, subset_closure hx₀⟩
  exact fun x hx => h.ge (mem_univ (⟨x, hx⟩ : U.Ω))

theorem volumeEqZero_7 (logDetEqMax : SpaceIsOpenCondition_5) (hU : U.MvPolynomialEvalCondition) {f : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f)
    (hd : U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0}) : volume (U.p '' {x ∈ U.Ω | f x = 0}) = 0 := by
  refine measure_null_of_locally_null _ ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := ballMembership_3 hU (hU.2.1 x hx.1)
  have := (hU.2.2.2 (U.p x)).to_subtype
  have hm := mem_ball_self (x := U.p x) hr
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds _ hr), measure_mono_null
    (t := ⋃ i, {ζ ∈ ball (U.p x) r | (f ∘ σ i) ζ = 0}) ?_ (measure_iUnion_null fun i => ?_)⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hyb⟩
    obtain ⟨i, -, hi⟩ := (hb _ hyb).surjOn (show y ∈ U.detLogIff (U.p y) from ⟨hy.1, rfl⟩)
    exact mem_iUnion.2 ⟨i, hyb, (congrArg f hi).trans hy.2⟩
  · exact (logDetEqMax n _ _ isOpen_ball (convex_ball _ _).isPreconnected (hf _ _ (hσ i).1)
      (valueNeZero_606 hU (hσ i).1 hm (hd ((hσ i).1.2.2 _ hm).1))).2.1

end Arithmetic.MilnorWood.BranchedCoverAnalysis.SurjOnNhdsWithinEqMapSubtypeCoeTheory
