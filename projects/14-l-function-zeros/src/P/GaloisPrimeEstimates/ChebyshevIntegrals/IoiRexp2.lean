module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.NormLeM

@[expose] public section

namespace ZeroFreeHalfPlane.SpaceIsOpenCondition_3

open Real MeasureTheory Filter Topology

noncomputable def ioiRexp_4 (r : ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) * D (t + u)

theorem ioiIdentity_7 {r : ℝ} (hr : 0 < r) :
    ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) = 1 / r := by
  have h := integral_exp_mul_Ioi (show -r < 0 by linarith) 0
  rw [mul_zero, Real.exp_zero] at h
  rw [h, neg_div_neg_eq]

theorem integrableOnGtRexp {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r t : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) :
    IntegrableOn (fun u => rexp (-r * u) * D (t + u)) (Set.Ioi 0) := by
  have hDrestrict := hD.continuous
  refine integrableOnIoi_4 (A := ‖D 0‖ + L * t) (B := L) hr L.2
    (Continuous.aestronglyMeasurable (by fun_prop)) fun u hu => ?_
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 := normBoundInProof_34 hD (by linarith : 0 ≤ t + u)
  calc rexp (-r * u) * ‖D (t + u)‖ ≤ rexp (-r * u) * (‖D 0‖ + L * (t + u)) := by gcongr
    _ = (‖D 0‖ + L * t + L * u) * rexp (-r * u) := by ring

theorem distBound_183 {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r t t' : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    dist (ioiRexp_4 r D t) (ioiRexp_4 r D t') ≤ L / r * dist t t' := by
  unfold ioiRexp_4
  rw [dist_eq_norm, ← integral_sub (integrableOnGtRexp hD hr ht)
    (integrableOnGtRexp hD hr ht')]
  calc ‖∫ u in Set.Ioi (0 : ℝ), (rexp (-r * u) * D (t + u) - rexp (-r * u) * D (t' + u))‖
      ≤ ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) * (L * dist t t') := by
        refine norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hr).mul_const _)
          (Eventually.of_forall fun u => ?_)
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        gcongr
        have h1 := hD.dist_le_mul (t + u) (t' + u)
        rwa [dist_add_right, dist_eq_norm] at h1
    _ = L / r * dist t t' := by
        rw [integral_mul_const, ioiIdentity_7 hr]
        ring

theorem tendstoIoiRexp_2 {D : ℝ → ℝ} {L : NNReal} (hD : LipschitzWith L D) {r c : ℝ}
    (hr : 0 < r) (hc : Tendsto D atTop (𝓝 c)) :
    Tendsto (ioiRexp_4 r D) atTop (𝓝 (c / r)) := by
  have hDrestrict := hD.continuous
  obtain ⟨M, hM⟩ := normLeM_5 hDrestrict hc
  have hlim : ∫ u in Set.Ioi (0 : ℝ), rexp (-r * u) * c = c / r := by
    rw [integral_mul_const, ioiIdentity_7 hr]
    ring
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => rexp (-r * u) * M) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t =>
      (by fun_prop : Continuous fun u => rexp (-r * u) * D (t + u)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with t ht
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hu' : (0 : ℝ) < u := hu
    gcongr
    exact hM _ (by linarith)
  · exact (exp_neg_integrableOn_Ioi 0 hr).mul_const M
  · exact Eventually.of_forall fun u =>
      (hc.comp (tendsto_atTop_add_const_right atTop u tendsto_id)).const_mul _

end ZeroFreeHalfPlane.SpaceIsOpenCondition_3
