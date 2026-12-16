import P.PadicFrobeniusMethod.FormalEtaleness.Core
import P.PadicFrobeniusMethod.FormalEtaleness.IsRegularOfIsLeftRegularDetMemSetOf

set_option autoImplicit false
namespace PureShimura.PadicEtaleCharts
theorem weierstrassPIdentity (elimBound : PadicFrobenius.SubringCountableCondition) : SubmoduleCondition_11 := fun s => by
  obtain ⟨c, -, hc⟩ := PadicFrobenius.FrobeniusMatrices.algebIdentity s.hH.1
  refine (sourceInProof_2.isDedekindDomainNeIsIntegral elimBound s c).imp fun _ h => ⟨h.1, fun p e a b O _ j φ N Z u G' Γ ⟨P, M, L, _⟩ z hu isUnitComap hs q => ?_⟩
  obtain ⟨c1, hp, -, -, -, hμ, co, -⟩ := h.2 p e a b
  subst a
  obtain ⟨Γ₀, w, k, up, e1, k1Impl, e2⟩ := sourceInProof_2.polynomialIdentity ((hc p _ hp c1 hμ).2 O _ P.2 (Ideal.mem_span_singleton_self _)) P z hu hs q
  obtain ⟨E, rfl⟩ := sourceInProof_2.spanIff_2.1 isUnitComap
  obtain ⟨x, hx, g, hg, e3Impl⟩ := co O j φ N Γ₀ w P M L up (sourceInProof_2.spanIff_2.2 ⟨-((p : O) ^ (2 * N + 1) • (Γ₀.map φ * E)), by
    rw [← e1, mul_add, mul_one, mul_smul_comm, smul_neg, smul_smul, ← pow_add, show 2 * N + (2 * N + 1) = 4 * N + 1 by ring,
      add_neg_cancel_right]⟩)
  exact ⟨x, hx, _, sourceInProof_2.mulAssocMulNonsingInvCancelLeft k1Impl.1 hg, by rw [e2, e3Impl, mul_assoc]⟩
end PureShimura.PadicEtaleCharts
