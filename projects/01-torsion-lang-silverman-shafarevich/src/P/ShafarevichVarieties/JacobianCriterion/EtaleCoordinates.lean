import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3
import P.ShafarevichVarieties.JacobianCriterion.QEqZero

set_option autoImplicit false

open MvPolynomial Topology SmoothHypersurfaces

namespace ProjectiveVarieties

theorem etaleCoordinates_6 : ExpSymSubmoduleValuationSubringData → EtaleCoordinates → IsIntegralCondition_2 := by
  intro matrixNeZero chartImpl N c G κ x f g y h0 h1 hy h2
  obtain ⟨σ, hσ, h3⟩ := chartImpl N c G κ x h0 h1
  obtain ⟨j1Impl, j2Impl⟩ := matrixNeZero N c ℂ G κ x h0 h1
  obtain ⟨h, n, m⟩ := j2Impl (gen G ⊔ Ideal.span {g}) f fun r => by
    obtain ⟨p, hp⟩ := idealMvPowerSeries_3.aevalIdentity_10 hy (r + 1)
    obtain ⟨q, hq, hm⟩ := j1Impl (f - g * p) (r + 1)
    obtain rfl := idealMvPowerSeries_3.qEqZero_5 hσ (h3.self_of_nhds.2.2 h0) (h3.mono fun _ u => ⟨u.1, u.2.1⟩) h2 hp hq hm
    rw [map_zero, sub_zero] at hm
    rw [← sub_add_cancel f (g * p)]
    exact add_mem (SetLike.le_def.1 (sup_le_sup le_sup_left (Ideal.pow_le_pow_right r.le_succ)) hm)
      (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g))))
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨f', rfl⟩ := Ideal.mem_span_singleton'.1 hb
  exact ⟨h, f', n, by rwa [← e, add_sub_cancel_right]⟩

end ProjectiveVarieties
