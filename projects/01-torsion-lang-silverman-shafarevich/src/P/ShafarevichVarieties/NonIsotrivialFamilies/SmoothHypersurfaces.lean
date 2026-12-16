import P.ShafarevichVarieties.NonIsotrivialFamilies.EuclideanSpaceDerivation
import P.ShafarevichVarieties.NonIsotrivialFamilies.CenterInvariant
set_option autoImplicit false

open MvPolynomial

namespace SmoothHypersurfaces

theorem smoothHypersurfaces_13 : NormedAddCommGroupInnerProduct_6 → FiniteTypeDerivationCondition := by
  intro gb n d r p c θ e l hm
  obtain ⟨a, K, hK, h⟩ := LieSubmoduleCondition.metricStrictBound (e.φ l)
  refine ⟨a * p, p.factorial * (√(2 / c) * K) ^ (2 * p), fun F ξ R hF hξ hR hb => ?_⟩
  have hp : 0 < K * R ^ a := by positivity
  have k := LieSubmoduleCondition.centerInvariant (p := p) (d := d) (fun v : Fin p → EuclideanSpace ℂ (Fin r × Fin r) => matrixGram v)
    (fun v M => (gb p _ v).2.2.1 M) (fun v B => (gb p _ v).2.2.2 B) (θ F) (finsuppAntidiagUniv n d) (fun α hα => LieSubmoduleCondition.asIdealEqP α hα)
    (val F (e.φ l)) (√(2 / c) * (K * R ^ a)) (by positivity) (fun η hη h1 => ?_) ξ hξ
  · refine k.trans (le_of_eq ?_)
    congr 1
    rw [← mul_assoc (√(2 / c)), mul_pow _ (R ^ a), ← pow_mul, mul_assoc (p.factorial : ℝ)]
    congr 3
    ring
  · by_cases hw : val F (e.φ l) = 0
    · rw [hw, norm_zero, zero_mul]; positivity
    · have hu : 0 < ‖val F (e.φ l)‖ := norm_pos_iff.2 hw
      have hs := hm.normLePow_2 (fun s => F + s • η) η 0 0 (‖val F (e.φ l)‖ / (K * R ^ a))
        (fun α s _ => (LieSubmoduleCondition.aevalNeIdeal F η α s).differentiableAt.differentiableWithinAt)
        (fun s hs => ⟨LieSubmoduleCondition.hom hF hη s, fun k _ φ x _ hx => ?_⟩) (Metric.mem_ball_self (div_pos hu hp))
        (fun α => LieSubmoduleCondition.aevalNeIdeal F η α 0)
      · rw [zero_smul, add_zero] at hs
        exact LieSubmoduleCondition.ackBound hm.pos hu hp hs
      · have h0 : val (F + s • η) (e.φ l) ≠ 0 := by
          have := h (fun α => F.coeff α) (fun α => η.coeff α) R hR hb h1 s (mem_ball_zero_iff.1 hs)
          rw [← LieSubmoduleCondition.aevalEqZero_4] at this
          exact this
        exact LieSubmoduleCondition.algebraMapLocalization (F + s • η) _ h0 _ (e.cert ℂ _ (LieSubmoduleCondition.hom hF hη s) l) k φ x hx

end SmoothHypersurfaces
