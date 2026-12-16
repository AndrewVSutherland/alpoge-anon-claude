import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.StatementEqProofType
set_option autoImplicit false

theorem CanonicalHeights.P.fin (hul : CanonicalHeights.AddSubgroupSubmoduleCondition_2) : CanonicalHeights.MvPolynomialEvalCondition_4 := by
  intro g I G _ _ e Λ u H ϑ y f
  obtain ⟨c, singleMembership⟩ := CanonicalHeights.P.submoduleInProof_4.both f.base.weierstrassPIdentity.1 f.base.weierstrassPIdentity.2 f.base.gEqInl f.base.ker f.base.tor
  refine ⟨fun R hR => ⟨fun K toXInProof two => ?_, fun l analyticAtInProof => ?_⟩, ?_⟩
  · obtain ⟨U, N, inlInr_2, hU, h⟩ := hul g G e Λ u f.base I H y K ⟨ϑ, f.aevalMemSubmodule_2, f.ne, f.val⟩
    exact singleMembership K U N inlInr_2 hU (fun z a m => ⟨fun p => toXInProof ((h z a m).1 p), (h z a m).2⟩) two
  · rw [c l analyticAtInProof.ne']
    exact Nat.cast_le.2 (Nat.pow_le_pow_right analyticAtInProof hR)
  · rw [c 2 two_ne_zero, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl]
