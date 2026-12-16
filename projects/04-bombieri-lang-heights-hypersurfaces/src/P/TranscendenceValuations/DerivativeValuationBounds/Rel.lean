import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.DerivativeValuationBounds.LinearMapIff
set_option autoImplicit false

namespace UniformBounds.UnreachableTacticUnusedTacticTheory
open UniformBoundedness.ReductionModP.J

theorem rel (uniformBounds : UniformBounds.UpdateSubringCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (aevalEqPolynomial : UniformBounds.SubmoduleAnalyticOnNhdCondition) : UniformBounds.MvPolynomialCardCondition := by
  intro k F L _ _ _ _ _ _ _ _ σ τ _ _ _ _ z D D' e f f' hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have elimMono := tagIdentity_2 f.tb f.dual f'.dual hF
  refine ⟨elimMono, fun O o m g γ => ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, h⟩
    have key : ∃ w : τ → L, (∀ i, w i ∈ O) ∧ O.valuation (evalInProof D u) ≤ O.valuation (evalInProof D' w) := by
      rcases valuationIff F L f'.fg τ (z ∘ e) D' f' O o with a | ⟨w, i, natDegreeBound, un⟩
      · obtain ⟨w, hw, q⟩ := a (evalInProof D u)
        exact ⟨w, hw, by rwa [one_mul, pow_one] at q⟩
      · refine ⟨w, (uniformBounds F L f'.fg τ O w i natDegreeBound).2.1, mvPolynomialDistinct_3 f.tb f'.tb f.dual elimMono hF O o.2 w natDegreeBound.1 (fun δ p q a ha => ?_) u hu⟩
        refine aevalEqPolynomial F L f'.fg τ O w i (δ.restrictScalars ℤ) natDegreeBound un ?_ a trivial ha
        rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) _
        · exact p c
        · exact q j
    obtain ⟨w, hw, q⟩ := key
    exact ⟨w, hw, h.trans (mul_le_mul_right (pow_le_pow_left' q m) γ)⟩
  · rintro ⟨u, hu, h⟩
    refine ⟨linearMapIff e z u, fun i => ?_, by rwa [evalIdentity_176 f.dual elimMono]⟩
    obtain ⟨x, rfl⟩ := (inlEqOne e).surjective i
    rw [elimIdentity_63]
    rcases x with j | b
    · exact hu j
    · obtain ⟨c, hc⟩ := hF b.1 b.2
      show z b.1 ∈ O
      rw [← hc]
      exact o.2 c

end UniformBounds.UnreachableTacticUnusedTacticTheory
