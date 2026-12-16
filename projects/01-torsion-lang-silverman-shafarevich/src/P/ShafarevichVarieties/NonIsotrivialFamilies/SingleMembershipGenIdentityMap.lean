import P.ShafarevichVarieties.HypersurfaceFiniteness.GenIdentityIndMap

open MvPolynomial Arithmetic Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic

namespace SmoothHypersurfaces

theorem singleMembershipGenIdentityMap : BombieriLang.CharZeroModelCondition_3 → CoeffEvalCondition → CharZeroMvPolynomialCondition_26 → CharZeroMvPolynomialCondition_33 := by
  intro singleMembership coeffIffRange rangeLeStar K ι _ _ _ s p m x ψ τ f genIdentity castAddEqEval ind pairIdentity fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ _ _ _ _ => Set.subsingleton_of_subsingleton.finite⟩
  obtain ⟨Y, Δ, j, π, hAlgebraMapNeZero_2, hπ, finsuppStrictBound, alt, oneLeValuation_3, -⟩ := rangeLeStar K ι s x ψ genIdentity castAddEqEval
  obtain ⟨e, q, c, c0, hq⟩ := finitePlaceLeHeight.formsImpl Y.x_zero Y.adjoin_x fun i => f * ackMembership τ i
  obtain ⟨G, g, -, g0Impl, h⟩ := singleMembership ℚ K Y Δ p m e τ _ q c ⟨∅, eq_top_iff.2 fun a _ => IntermediateField.algebraMap_mem _ a⟩ (finitePlaceLeHeight.ringHomBound coeffIffRange finsuppStrictBound alt p0 ind pairIdentity fr) c0 hq
  obtain ⟨u, w, u0, hw, t⟩ := finitePlaceLeHeight.pull hAlgebraMapNeZero_2 hπ c0 pairIdentity (fun i => (hq i).2) g0Impl
  refine ⟨u, w, u0, hw, fun F _ _ T fg => (h F T fg).subset ?_⟩
  rintro v ⟨y, on, n, good, hvImpl⟩
  obtain ⟨t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := t F y _ rfl on n
  exact ⟨_, ⟨t1, fun P _ _ => t2 P⟩, t3Impl, oneLeValuation_3 F T y on good, fun i => by rw [hvImpl, ltOfLeOfNeSubAddCancel, div_mul_cancel₀ _ univPiFinset]⟩

end SmoothHypersurfaces
