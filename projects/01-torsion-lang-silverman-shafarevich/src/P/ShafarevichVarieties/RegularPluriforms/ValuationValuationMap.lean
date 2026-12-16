import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces

namespace ProjectiveVarieties.B

theorem valuationValuationMap : RingsProductRootAdaptData → ValuationSubringIsDiscreteCondition_4 := by
  intro _ R _ V π γ e natDegreeBound ⟨hAlgebraMapNeZero_2, isUnitInProof_122, un⟩ fx valuationLtOne_6 he ev
  have p0 : 0 < V.valuation π := (Valuation.pos_iff _).2 hAlgebraMapNeZero_2
  have mem : ∀ x ∈ V, γ x ∈ V := fun x h => by
    simpa using V.add_mem _ _ ((V.valuation_le_one_iff _).1 (valuationLtOne_6 x h).le) h
  have finrankEqSubmodule : ∀ (i : ℕ), ∀ x ∈ V, (γ ^ i) x ∈ V ∧ V.valuation ((γ ^ i) x - x) < 1 := fun i => by
    induction i with
    | zero => exact fun x h => ⟨h, by simp⟩
    | succ i ih =>
      refine fun x h => ?_
      rw [pow_succ', RingAut.mul_apply, ← sub_add_sub_cancel _ ((γ ^ i) x) x]
      exact ⟨mem _ (ih x h).1, V.valuation.map_add_lt (valuationLtOne_6 _ (ih x h).1) (ih x h).2⟩
  have fpImpl : ∀ i : ℕ, (γ ^ i) π = π := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', RingAut.mul_apply, ih, fx]
  have key : ∀ x ∈ V, ∀ n : ℕ, (γ x - x) / π ^ n ∈ V := fun x h n => by
    induction n with
    | zero => simpa using V.toSubring.sub_mem (mem x h) h
    | succ n ih =>
      have s : ∑ i ∈ Finset.range e, (γ ^ i) ((γ x - x) / π ^ n) = 0 := by
        simp only [map_div₀, map_pow, fpImpl, map_sub, ← RingAut.mul_apply, ← pow_succ, ← Finset.sum_div]
        rw [Finset.sum_range_sub fun i => (γ ^ i) x, he, pow_zero, sub_self, zero_div]
      have t := V.valuation.map_sum_lt (s := Finset.range e) one_ne_zero fun i _ => (finrankEqSubmodule i _ ih).2
      rw [Finset.sum_sub_distrib, s, zero_sub, Valuation.map_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        map_mul, ev, one_mul] at t
      rw [pow_succ, ← div_div, ← V.valuation_le_one_iff, map_div₀, div_le_one₀ p0]
      exact un _ t
  have fix : ∀ x ∈ V, γ x = x := fun x h => by
    let ϖ : V := ⟨π, (V.valuation_le_one_iff _).1 isUnitInProof_122.le⟩
    have : (⟨γ x - x, V.toSubring.sub_mem (mem x h) h⟩ : V) ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal V ^ n := by
      refine Ideal.mem_iInf.2 fun n => ?_
      have := Ideal.mul_mem_left _ (⟨_, key x h n⟩ : V) (Ideal.pow_mem_pow ((V.valuation_lt_one_iff ϖ).2 isUnitInProof_122) n)
      convert this using 1
      exact Subtype.ext (div_mul_cancel₀ _ (pow_ne_zero n hAlgebraMapNeZero_2)).symm
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal V).ne_top] at this
    exact sub_eq_zero.1 (congrArg Subtype.val this)
  refine RingEquiv.ext fun x => (V.mem_or_inv_mem x).elim (fix x) fun h => inv_injective ?_
  rw [← map_inv₀, fix _ h]
  rfl

end ProjectiveVarieties.B
