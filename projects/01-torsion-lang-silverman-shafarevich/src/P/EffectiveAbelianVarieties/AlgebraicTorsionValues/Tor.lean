import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.Move
set_option autoImplicit false

open CategoryTheory CanonicalHeights.P.DimFinrankCondition in
theorem CanonicalHeights.P.tor (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (mod : CanonicalHeights.CharZeroCardCondition) (overSpec : CanonicalHeights.FiniteDimensionalFinrankCondition) (vr : CanonicalHeights.NumberFieldSubalgebraCondition_5) (canonicalHeights_15 : CanonicalHeights.ElimInrEmbeddingCondition) (fin : CanonicalHeights.MvPolynomialEvalCondition_4) (isTranscendenceBasisEqTrdeg : CanonicalHeights.ElimInrInjectiveCondition) : CanonicalHeights.TorsionPointsIsOfFinAddOrder := by
  intro co ι T D _ _ _ k R β x ξ τ M singleMembership
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, c, θ, h, Λ, u, H, ϑ, f⟩ := CanonicalHeights.P.TorFiniteLengthLeTheory.existsArithmeticAbelianHeights mod overSpec vr canonicalHeights_15 M (IsAlgClosed.lift (R := ℚ) (S := CanonicalHeights.Q) (M := ℂ)).toRingHom
  have d : A.dim ≤ R := mulMemOfReal ((fin _ _ _ _ _ _ _ _ _ f).2.ge.trans (singleMembership.2 2 two_pos))
  have t := (co R _ k ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ le_rfl d d).2.2.2.2.1.2
  simp only [isOfFinOrder_iff_pow_eq_one] at t
  have r : 2 ≤ R := by have := M.le; omega
  have a : ack 6 (R + 9) ≤ CanonicalHeights.mapDomainEqDegree 8 (ack 6 (CanonicalHeights.mapDomainEqDegree 9 R)) :=
    (ack_le_ack le_rfl ((Nat.add_le_add_left (by omega) R).trans (canonicalHeights_6.2.1 9 R))).trans ((Nat.le_add_right _ _).trans (canonicalHeights_6.2.1 8 _))
  exact ((countImpl (θ.toAddMonoidHom.comp (CanonicalHeights.up A)) (θ.injective.comp (isTranscendenceBasisEqTrdeg k A _ c).2.1) h).trans t).trans (Nat.cast_le.2
    (ackBound ((r.trans (Nat.le_add_right R 9)).trans (lt_ack_right 6 _).le) ((canonicalHeights_6.2.2.1 8 _ _ a).trans (canonicalHeights_6.2.2.2.2.2 6 R (by omega) r).2) Module.finrank_pos))
