import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc8
import P.ShafarevichVarieties.HormanderL2Estimates.OfRealSetLIntegralMono
set_option autoImplicit false

open Metric Filter Topology Arithmetic.Hyperbolic

namespace ProjectiveVarieties

theorem SupportCompSubsetLeMemNhdsTheory.logGt_4 (z : ExplicitBoundsAndL2Inputs) {n : ℕ} (m : ℕ) {Z : UniformlyEncardCondition n} {W : Space n × ℂ → ℝ} (h : IntegralIdentityLogCondition Z W) {ε : ℝ} (hε : 0 < ε) :
    Z.ExpConditionCondition fun q => m * Real.log (max (W q) ε) := fun U t s => by
  have c := SupportCompSubsetLeMemNhdsTheory.analyticAtEqDet (h.2.2.1 U t s) m hε
  have wt : ExpCondition U fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) := ⟨c.upperSemicontinuousOn, fun y hy =>
    ⟨_, (c.continuousAt (s.1.mem_nhds hy)).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  have p := h.2.2.2 ε hε U t s
  refine ⟨wt, (z.birationalInProof_8 n U _ s.1 wt).2 ⟨wt, fun y v hvImpl => ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (((z.birationalInProof_8 n U _ s.1 p.1).1 p.2).2 y v hvImpl) m.cast_nonneg).trans_eq
    (Real.circleAverage_fun_smul (a := (m : ℝ))).symm

theorem qualitativeNaturalAbc_10 : ExplicitBoundsAndL2Inputs → SpaceClosedBallCondition_3 → SpaceNNRealCondition_3 → SpaceNNRealCondition_2 := fun z T M n m Z W h => by
  obtain ⟨q, hq, pos⟩ := h.2.1
  obtain ⟨a₀, ha₀⟩ := (z.openPartialHomeomorphEqTarget n 0 0 Z Fin.elim0).2.2.exists
  obtain ⟨-, -, t, sh, e, -⟩ := ha₀ q hq
  have hy : q.1 ∈ ball q.1 (Z.completionIdentity a₀ q.1) := mem_ball_self (SupportCompSubsetLeMemNhdsTheory.mvPolynomialPos a₀ hq.2)
  have pos' : 0 < W (q.1, t q.1) := by
    rw [e]
    exact pos
  obtain ⟨r, tendstoGtAtTop, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (SupportCompSubsetLeMemNhdsTheory.low (ρ := fun ξ => W (ξ, t ξ)) sh.1 (h.2.2.1 _ t sh) hy pos')
  obtain ⟨a, ha⟩ := T n Z
  obtain ⟨C, hC⟩ := ha _ t q.1 r sh fun ξ k => (hr k).1
  obtain ⟨g, g0Impl, g1, g2⟩ := SupportCompSubsetLeMemNhdsTheory.contDiffEqFderiv q.1 tendstoGtAtTop
  have addBound : 0 < r / 3 := by linarith
  refine ⟨a, SupportCompSubsetLeMemNhdsTheory.sMemEval (submoduleInProof_7 := Z.IsOpenDifferentiableOnCondition) (OpensDifferentiableAtToMulData := Z.DifferentiableOnCondition) (P := Z.pts) (γ := Z.completionIdentity a)
    (L := fun ξ => Real.log (1 + detIdentity (ξ - q.1))) (L₀ := fun ξ => Real.log (1 + detIdentity ξ))
    (D := fun ξ => detIdentity fun j => fderivInProof_2 g ξ (tendstoGtAtTop_3 j)) (g := g) (t := t) (w := fun ε q => m * Real.log (max (W q) ε))
    (c := m * Real.log (W (q.1, t q.1) / 2)) (b := Real.log (1 + (r / 3) ^ 2)) (r := r) (C := C)
    (fun U t s => ⟨s.1, fun ξ k => ⟨s.2.2 ξ k, SupportCompSubsetLeMemNhdsTheory.mvPolynomialPos a (s.2.2 ξ k).2⟩, fun ε hε => SupportCompSubsetLeMemNhdsTheory.analyticAtEqDet (h.2.2.1 U t s) m hε,
      fun f hf => (hf U t s).continuousOn⟩)
    (SupportCompSubsetLeMemNhdsTheory.mvPolynomialGt_27 Z.metricStrictBound a) (SupportCompSubsetLeMemNhdsTheory.logGt_10 q.1) SupportCompSubsetLeMemNhdsTheory.logGt_8 (SupportCompSubsetLeMemNhdsTheory.continuousGtFderiv_2 g0Impl.1 tendstoGtAtTop_3) sh hy
    (fun ε hε ε' k q => mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_max_of_lt_right hε) (max_le_max le_rfl k)) m.cast_nonneg)
    (fun ε ξ k => mul_le_mul_of_nonneg_left (Real.log_le_log (half_pos pos')
      (le_max_of_le_left (hr (ball_subset_closedBall k)).2)) m.cast_nonneg)
    (fun ξ => ⟨g1 ξ, fun k => image_eq_zero_of_notMem_tsupport fun u => k (g0Impl.2.2 u)⟩)
    (Eventually.mono (ball_mem_nhds q.1 addBound) fun ξ k => (g2 ξ k).1) (Real.log_pos (lt_add_of_pos_right 1 (pow_pos addBound 2)))
    (fun ξ => ?_) ?_ (SupportCompSubsetLeMemNhdsTheory.shift q.1) (fun ε hε l hl => hC _ l g (SupportCompSubsetLeMemNhdsTheory.logGt_4 z m h hε) hl g0Impl) (M n Z)⟩
  · by_cases k : ξ ∈ ball q.1 (r / 3)
    · exact Or.inl (by simp [detIdentity, fderivInProof_2, (g2 ξ k).2])
    · exact Or.inr (SupportCompSubsetLeMemNhdsTheory.signIdentity addBound k)
  · simp [detIdentity]

end ProjectiveVarieties
