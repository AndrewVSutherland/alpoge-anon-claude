import Mathlib

open Filter Topology

namespace Arithmetic.MilnorWood.VolumePositivity.MetricBallTheory.TopologicalSpaceSpaceCondition.HasStrictDerivAtPowHasStrictDerivTheory

theorem differentiableOnInProof_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (hm : 0 < m)
    {O : Set E} {h G : E → ℂ} (hO : IsOpen O) (hh : ContinuousOn h O) (hG : DifferentiableOn ℂ G O)
    (hpowImpl : ∀ ξ ∈ O, h ξ ^ m = G ξ) (hNeInProof : ∀ ξ ∈ O, G ξ ≠ 0) : DifferentiableOn ℂ h O := by
  intro ξ hξ
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw₀ : h ξ ≠ 0 := by
    intro h0
    apply hNeInProof ξ hξ
    rw [← hpowImpl ξ hξ, h0, zero_pow hm.ne']
  have hd : HasStrictDerivAt (fun w : ℂ => w ^ m) ((m : ℂ) * h ξ ^ (m - 1)) (h ξ) := hasStrictDerivAt_pow m (h ξ)
  have hd0Impl : (m : ℂ) * h ξ ^ (m - 1) ≠ 0 := mul_ne_zero hmC (pow_ne_zero _ hw₀)
  have hleft := hd.eventually_left_inverse hd0Impl
  have hcont : ContinuousAt h ξ := hh.continuousAt (hO.mem_nhds hξ)
  have logHeightLeFinrank : ∀ᶠ ζ in 𝓝 ξ, h ζ = (hd.localInverse _ _ _ hd0Impl ∘ G) ζ := by
    filter_upwards [hcont.eventually hleft, hO.mem_nhds hξ] with ζ h1 h2
    rw [Function.comp_apply, ← hpowImpl ζ h2]
    exact h1.symm
  have hgd : DifferentiableAt ℂ (hd.localInverse _ _ _ hd0Impl) (G ξ) := by
    have := (hd.to_localInverse hd0Impl).hasDerivAt.differentiableAt
    rwa [hpowImpl ξ hξ] at this
  have differentiableAtInProof_33 : DifferentiableAt ℂ G ξ := (hG ξ hξ).differentiableAt (hO.mem_nhds hξ)
  exact ((hgd.comp ξ differentiableAtInProof_33).congr_of_eventuallyEq logHeightLeFinrank).differentiableWithinAt

end Arithmetic.MilnorWood.VolumePositivity.MetricBallTheory.TopologicalSpaceSpaceCondition.HasStrictDerivAtPowHasStrictDerivTheory
