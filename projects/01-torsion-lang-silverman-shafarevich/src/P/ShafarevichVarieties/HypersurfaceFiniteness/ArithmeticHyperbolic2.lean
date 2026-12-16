import P.ShafarevichVarieties.HypersurfaceFiniteness.FramesData
import P.ShafarevichVarieties.HypersurfaceFiniteness.DerivFderiv

set_option autoImplicit false
open Topology Filter
open scoped Matrix
open MvPolynomial Metric Arithmetic Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic

namespace ProjectiveVarieties

theorem arithmeticHyperbolic_5 : SpaceContDiffAtCondition → DerivationSpaceCondition := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o analyticAtInProof_2 elimMono h
  obtain ⟨cW, hP⟩ := hW.2 U Φ V o analyticAtInProof_2 fun y m => ⟨(h y m).2.1, (h y m).2.2⟩
  have addBound_2 : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m =>
    ((cW.continuousAt (o.mem_nhds m)).mul ((elimMono y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (addBound_2 y m).continuousWithinAt,
    fun y m => ⟨_, (addBound_2 y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨c, c0, c2⟩ := hP y m
  obtain ⟨c', c1, c3Impl⟩ := SmoothHypersurfaces.submonoidCondition_3.sumBound (V := fun _ : Space p => (1 : Matrix (Fin p) (Fin p) ℂ)) (y := y)
    continuousAt_const (by simp) c0
  obtain ⟨r, tendstoGtAtTop, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (c3Impl.and (o.mem_nhds m)))
  refine ⟨r, tendstoGtAtTop, c', c1, fun z hz ψ hψ valuationBound M hM => ?_⟩
  obtain ⟨s1, s2, s3Impl⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (M j)
  have e : M j ᵥ* (1 : Matrix (Fin p) (Fin p) ℂ) = M j := Matrix.vecMul_one _
  beta_reduce
  rw [e]
  exact SmoothHypersurfaces.submonoidCondition_3.submoduleEqTop (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (elimMono z s3Impl) (h z s3Impl).1 a1 a2 a3 valuationBound

end ProjectiveVarieties
