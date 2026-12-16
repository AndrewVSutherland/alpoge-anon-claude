import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
set_option autoImplicit false

namespace ProjectiveVarieties.C
open Filter SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl ProjectiveVarieties.E

theorem topSmoothHypersurfacesMap : ConductorGenConditionEffectiveData → CharZeroAlgebraicIndependent_9 → CharZeroAdjoinCondition_7 := by
  intro o ce ι K _ _ _ p m y τ π top algebraicIndependentElim hAlgebraMapNeZero_2 h
  obtain ⟨q, c, z, Ξ, t, h1, h2, h3⟩ := ce ι K p m y τ π algebraicIndependentElim h
  obtain ⟨δ, e2⟩ := (o.smoothHypersurfaces ℚ K).2.1 p τ algebraicIndependentElim
  have lieLeNorm : ∀ (O : ValuationSubring K) (x : K), x ≠ 0 → x⁻¹ ∈ O → 1 ≤ O.valuation x := fun O x n a =>
    (inv_le_one₀ ((O.valuation.pos_iff).2 n)).1 ((map_inv₀ O.valuation x).ge.trans ((O.valuation_le_one_iff _).2 a))
  have i1Impl : ∀ (O : ValuationSubring K), ∀ x ∈ O, 1 ≤ O.valuation (projectiveVarieties x) := fun O x a => by
    unfold projectiveVarieties
    split_ifs with n
    · exact (map_one _).ge
    exact lieLeNorm O _ (inv_ne_zero n) ((inv_inv x).symm ▸ a)
  have matrixInProof_26 : ∀ (O : ValuationSubring K) h, (∀ i (I : Fin m → Fin p), ackMembership τ i * singleIdentity_2 π (t h ∘ I) ∈ O) → (∀ u, Ξ h u ∈ O) → ∀ u, 1 ≤ O.valuation (oneLeValuation τ π (Ξ h) (t h) u) := by
    rintro O h a b (⟨_ | i, I⟩ | u)
    exacts [i1Impl O _ (a 0 I), i1Impl O _ (a i.succ I), i1Impl O _ (b u)]
  have comapIffValuation : ∀ᶠ k in atTop, ElimCondition_2 k y τ π z Ξ t := (o.searchInProof_6 Unit _ K c _ _ _ fun O v _ => (h3 O v).imp fun h r k _ => matrixInProof_26 O h r.1 (fun u => (r.2 u).1) k).and
    (o.searchInProof_6 ι _ K c y _ _ fun O v w => (h3 O v).imp fun h r k => by
      rcases k with k | u
      · exact fun _ => matrixInProof_26 O h r.1 (fun u => (r.2 u).1) k
      intro a
      show 1 ≤ O.valuation (projectiveVarieties_3 _ _)
      unfold projectiveVarieties_3
      split_ifs with n
      · exact (map_one _).ge
      have e := ((r.2 _).2 w).resolve_right (lieLeNorm O _ (fun e => n (by simp [e])) a).not_gt
      rcases u with u | u
      · exact e.ge
      · exact ((map_inv₀ _ _).trans ((congrArg _ e).trans inv_one)).ge)
  have aLePow := fun t => (o.sized ι K y t).1 (top.ge IntermediateField.mem_top)
  have rtImpl := fun l => ((o.sized _ K τ (z l)).2 (isAlgebraic_algebraMap (⟨z l, (h1 l).2⟩ : IntermediateField.adjoin ℚ (Set.range τ)))).2 δ e2
  filter_upwards [comapIffValuation, eventually_ge_atTop q, eventually_ge_atTop c, eventually_ge_atTop m, eventually_all.2 fun I => aLePow (π I), eventually_all.2 fun a => aLePow (τ a),
    eventually_all.2 fun l => (aLePow (z l)).and (rtImpl l), eventually_all.2 fun h => (eventually_all.2 fun u => aLePow (Ξ h u)).and
      (eventually_all.2 fun a => eventually_all.2 fun b => aLePow (t h a b))] with b a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 E
  exact ⟨q, a2, c, a3, m, a4Impl, z, fun l a => δ a (z l), Ξ, t, π, fun P _ w => (algebraicIndependentElim.restrictScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero P w,
    hAlgebraMapNeZero_2, ackBound_2, fun a => ⟨algebraicIndependentElim.ne_zero a, ackBound_3 a⟩, fun l => ⟨(h1 l).1, a7 l⟩, fun h => ⟨(ackBound_5 h).1, fun a i => ⟨(ackBound_5 h).2 a i, (h2 h (δ i) a).symm.trans (e2 i a)⟩⟩, a1⟩

end ProjectiveVarieties.C
