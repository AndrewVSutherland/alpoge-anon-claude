import P.ShafarevichVarieties.HypersurfaceFiniteness.ExplicitBounds
import P.ShafarevichVarieties.HypersurfaceFiniteness.DerivFderiv

set_option autoImplicit false
open Topology Filter
open scoped Matrix

namespace SmoothHypersurfaces

theorem arithmeticHyperbolic_5 : Arithmetic.Hyperbolic.SpaceContDiffAtCondition → DerivationSpaceCondition := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o analyticAtInProof_2 elimMono cVImpl h
  have H := fun y (m : y ∈ U) => hW.2 _ (𝓝 y) Φ (Φ y) fun a => (analyticAtInProof_2 a y m).continuousAt
  have addBound_2 : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m => by
    have c1 : ContinuousAt (fun y => W (Φ y)) y := (H y m).1
    have c2 := (c1.mul ((elimMono y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
    exact c2
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (addBound_2 y m).continuousWithinAt,
    fun y m => ⟨_, (addBound_2 y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨-, c, c0, c2⟩ := H y m
  obtain ⟨c', c1, c3Impl⟩ := submonoidCondition_3.sumBound (cVImpl.continuousAt (o.mem_nhds m)) (h y m).2.1 c0
  have ofNatCond : ∀ᶠ z in 𝓝 y, z ∈ U := o.mem_nhds m
  obtain ⟨r, tendstoGtAtTop, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (c3Impl.and ofNatCond))
  refine ⟨r, tendstoGtAtTop, c', c1, fun z hz ψ hψ valuationBound M hM => ?_⟩
  obtain ⟨s1, s2, s3Impl⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (fun s => Φ (z + s • M j)) (M j ᵥ* V z) (by simp) fun a =>
    submonoidCondition_3.aevalEqPolynomial (f := fun y => Φ y a) (b := fun y i => Φ y (δ i a)) (analyticAtInProof_2 a z s3Impl) ((h z s3Impl).2.2 a) (M j)
  exact submonoidCondition_3.submoduleEqTop (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (elimMono z s3Impl) (h z s3Impl).1 a1 a2 a3 valuationBound

end SmoothHypersurfaces
