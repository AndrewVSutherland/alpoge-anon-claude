import P.ShafarevichVarieties.EffectiveVarietyCounts.ComputableConditionCountPData
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl ProjectiveVarieties.E ProjectiveVarieties.B ProjectiveVarieties.C ProjectiveVarieties.K.GeneralPositionImpl

namespace ProjectiveVarieties.L

theorem addBoundInjectiveIdentityMap : ConductorGenConditionEffectiveData → IdealBirationalCaseCondition_2 → IdealCardCondition → F.NumberFieldIdealCondition_2 → G.CharZeroGenerateCondition → G.CharZeroGenerateCondition_2 → G.CharZeroIdealCondition → G.IdealBirationalCondition →
    GeneralCase.General := by
  rintro o ⟨f, hf, sz⟩ ⟨g, hg, addBound_2⟩ sumLeMul am injectiveIdentity ge mulIdentity_5
  refine ⟨fun σ => f σ + g σ, ((o.searchInProof _ _).2 hf hg).1, ?_⟩
  rintro N n d K _ _ S _ rfl
  have r1 : 1 ≤ 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have c0 : 0 ≤ SmoothHypersurfaces.EffectiveCase.cond S := add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun v _ =>
    Real.log_natCast_nonneg _)) ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)
  have up : ∀ c ≤ f (N + d) + g (N + d), (2 * finrank ℚ K : ℝ) ^ c * SmoothHypersurfaces.EffectiveCase.cond S ≤
      ((2 * finrank ℚ K) ^ (f (N + d) + g (N + d)) : ℕ) * SmoothHypersurfaces.EffectiveCase.cond S := fun c l =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right r1 l) c0
  have valuationLtOne : ∀ I : Ideal (AddSubmonoidSubmoduleCarrier N K), FieldCase.IsGeneral n d I → FieldCase.GoodOutside n S I → BirationalCase.IsSmoothIsSaturatedCondition n d S I :=
    fun I i h => ⟨i.1, i.2.1, i.2.2, sumLeMul N n d K S I i.1 i.2.1 h⟩
  obtain ⟨T, c, h⟩ := addBound_2 _ N n d K S le_rfl
  have c' := c.trans (Real.exp_le_exp.2 (up _ (Nat.le_add_left _ _)))
  obtain ⟨gen, iso⟩ := G.idealIsGeneral am injectiveIdentity ge (N := N) (n := n) (d := d) (K := K)
  obtain ⟨T', l, h'⟩ := mulIdentity_5 N K {I | GeneralTypeCase.IsRigid n d I ∧ FieldCase.GoodOutside n S I} T fun I k => h I (valuationLtOne I (gen I k.1) k.2)
  refine ⟨fun I i k => IsAlgebraicAffineHeightCondition.up (Nat.pow_le_pow_right r1 (Nat.le_add_right _ _)) (up _ (Nat.le_add_right _ _))
    (sz _ N n d K S le_rfl I (valuationLtOne I i k)), ⟨T, c', fun I i k => h I (valuationLtOne I i k)⟩, T', (Nat.cast_le.2 l).trans c', fun I a b => ?_⟩
  obtain ⟨J, m, k, R, _, _, x, x', e, e'⟩ := h' I ⟨a, b⟩
  exact ⟨J, m, R, _, _, x, x', e, e', iso I J R x x' a k.1 e e'⟩

end ProjectiveVarieties.L
