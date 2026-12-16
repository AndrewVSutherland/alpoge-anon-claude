import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData
import P.ShafarevichVarieties.LocalTrivialisations.SumIdentity

set_option autoImplicit false

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties.Hodge

theorem targetSelfOMap : MvPolynomialEvalCondition_2 → ContinuousSurjectiveCondition → SubmonoidConditionCondition_5 := by
  intro _ hL n a Z Γ Y π Ω hc μ hT
  obtain ⟨w', f', hT⟩ := hT
  obtain ⟨-, -, -, hU, -, hS⟩ := hL n a Z Γ Y π Ω hc
  refine ⟨fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y, fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y, fun c x differentiableAtGtTop hx => ?_⟩
  obtain ⟨c', up, ev⟩ := hS c x hx
  have t0 : ∀ i, c x ∈ (c' i).target := ev.self_of_nhds.1
  have U := fun i => (hU (c' i) c (up i)).2.1
  have H : ∀ i, (∀ᶠ z in 𝓝 (c x), ContDiffAt ℝ ∞ (chartAtEtaleCoordinates w' (c' i)) z ∧
      normLeSingle (chartAtToP (μ ∘ π) (c' i) z) = normLeSingle (fderiv ℝ (chartAtEtaleCoordinates w' (c' i)) z)) ∧ ContDiffAt ℝ ∞ (f' ∘ (c' i).symm) (c x) ∧
      ∀ k, isPullbackSpec k (f' ∘ (c' i).symm) (c x) = ∑ j, chartAtEtaleCoordinates w' (c' i) (c x) j * pullToP Y.g (c' i) (c x) j k := by
    intro i
    obtain ⟨⟨-, -, h1⟩, h2⟩ := hT (c' i) ((c' i).symm (c x)) ((hU (c' i) c (up i)).1 differentiableAtGtTop) ((c' i).map_target (t0 i))
    rw [(c' i).right_inv (t0 i)] at h1 h2
    exact ⟨h1, h2⟩
  have eVImpl : chartAtEtaleCoordinates (fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y) c =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, chartAtEtaleCoordinates w' (c' i) z := by
    filter_upwards [ev] with z hz
    have e : ∀ i, chartAtEtaleCoordinates w' (c' i) z = chartAtInProof c z (w' ((c' i).symm z)) := fun i => by
      rw [← (U i z (hz.1 i)).2.2.2]
      rfl
    change chartAtInProof c z ((a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, w' y) = _
    rw [OverIndepCondition.ringHomBound hz.2 w', map_smul, map_sum, Finset.sum_congr rfl fun i _ => e i]
  have iooCarrier : ((fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y) ∘ c.symm) =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, (f' ∘ (c' i).symm) z := by
    filter_upwards [ev] with z hz
    change (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, f' y = _
    rw [OverIndepCondition.ringHomBound hz.2 f']
    rfl
  have mF := OverIndepCondition.eNNRealLeBall _ iooCarrier fun i => (H i).2.1
  refine ⟨⟨differentiableAtGtTop, hx, ?_⟩, mF.1, fun k => ?_⟩
  · filter_upwards [ev, eVImpl.eventuallyEq_nhds, eventually_all.2 fun i => (H i).1] with z hz h1 h2
    have m := OverIndepCondition.eNNRealLeBall _ h1 fun i => (h2 i).1
    refine ⟨m.1, ?_⟩
    rw [m.2]
    refine OverIndepCondition.addEqSum_16 hc.inrGt_2.1 (Jm n) _ _ fun i => ?_
    obtain ⟨-, u1, primrecGtUnpair, wittVector⟩ := U i z (hz.1 i)
    have e : chartAtToP (μ ∘ π) (c' i) z = chartAtToP μ c z := by
      simp only [chartAtToP, Function.comp_apply, u1, primrecGtUnpair, wittVector]
    have h3 := (h2 i).2
    rw [e] at h3
    exact h3
  · rw [isPullbackSpec, mF.2, eVImpl.self_of_nhds]
    refine OverIndepCondition.sumIdentity_390 _ _ _ _ _ (fun j => pullToP Z.g c (c x) j k) fun i => ?_
    obtain ⟨-, u1, primrecGtUnpair, -⟩ := U i _ (t0 i)
    have e : pullToP Y.g (c' i) (c x) = pullToP Z.g c (c x) := by
      rw [pullToP, pullToP, hc.g, u1, primrecGtUnpair]
    have h3 := (H i).2.2 k
    rw [e] at h3
    exact h3

end ProjectiveVarieties.Hodge
