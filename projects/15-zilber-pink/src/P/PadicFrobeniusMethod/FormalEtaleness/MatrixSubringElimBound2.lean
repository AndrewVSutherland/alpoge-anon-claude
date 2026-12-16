import P.PadicFrobeniusMethod.FormalEtaleness.WeierstrassPIdentity
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesConstantCoeff
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring7
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
namespace PureShimura.PadicEtaleCharts
theorem matrixSubringElimBound (elimBound : PadicFrobenius.SubringCountableCondition) : MvPolynomialTopCondition_115 := fun s => by
  obtain ⟨c, -, hc⟩ := PadicFrobenius.FrobeniusMatrices.matrixSubring_2 s.hH.1
  refine (sourceInProof_2.matrixSubring_9 elimBound s c).instMaxInProof fun _ h => ⟨h.1, fun p e a b O _ j φ N Z u G' Γ ⟨P, M, L, _⟩ z hu isUnitComap hs q => ?_⟩
  obtain ⟨c1, hp, -, -, -, hμ, co, -⟩ := h.2 p e a b
  subst a
  obtain ⟨Γ₀, w, k, up, e1, k1Impl, e2⟩ := sourceInProof_2.polynomialIdentity ((hc p _ hp c1 hμ).2 O _ P.2 (Ideal.mem_span_singleton_self _)) P z hu hs q
  obtain ⟨E, rfl⟩ := sourceInProof_2.spanIff_2.1 isUnitComap
  obtain ⟨x, hx, g, hg, e3Impl⟩ := co O j φ N Γ₀ w P M L up (sourceInProof_2.spanIff_2.2 ⟨-((p : O) ^ (2 * N + 1) • (Γ₀.map φ * E)), by
    rw [← e1, mul_add, mul_one, mul_smul_comm, smul_neg, smul_smul, ← pow_add, show 2 * N + (2 * N + 1) = 4 * N + 1 by ring,
      add_neg_cancel_right]⟩)
  exact ⟨x, hx, _, sourceInProof_2.mulAssocMulNonsingInvCancelLeft k1Impl.1 hg, by rw [e2, e3Impl, mul_assoc]⟩
end PureShimura.PadicEtaleCharts
