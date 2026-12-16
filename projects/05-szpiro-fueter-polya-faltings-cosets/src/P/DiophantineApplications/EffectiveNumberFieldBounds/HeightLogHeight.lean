module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.CorollariesCondition4

@[expose] public section

namespace Corollaries.HeightOneSpectrumIsDedekindDomainTheory

open NumberField IsDedekindDomain AbcStatement

variable {F : Type} [Field F] [NumberField F]

private lemma posLogEqLog_5 (v : HeightOneSpectrum (𝓞 F)) (y : F) :
    Real.posLog (FinitePlace.mk v y) =
      (isIntegralAdjoin_3 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  rcases eq_or_ne y 0 with rfl | hy
  · simp [isIntegralAdjoin_3]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v.valuation F y = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hy)).symm⟩
  have hL : 0 < Real.log (Ideal.absNorm v.asIdeal) := Real.log_pos <| by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [hk, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, isIntegralAdjoin_3, hk,
    WithZero.log_exp]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [Real.posLog, Real.log_zpow]
  rcases le_or_gt 0 k with hk0Impl | hk0Impl
  · rw [max_eq_right (mul_nonneg (by exact_mod_cast hk0Impl) hL.le)]
    have hknImpl : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0Impl
    rw [hknImpl]
  · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk0Impl.le) hL.le),
      Int.toNat_eq_zero.2 hk0Impl.le]
    simp

private lemma valuationLogBound (y : F) : valuationLog y ≤ ht y := by
  unfold valuationLog ht
  gcongr
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum, NumberField.logHeight₁_eq]
  have h : ∀ w : FinitePlace F,
      (isIntegralAdjoin_3 (FinitePlace.equivHeightOneSpectrum w) y : ℝ) *
        Real.log (Ideal.absNorm (FinitePlace.equivHeightOneSpectrum w).asIdeal) =
        Real.posLog (w y) := fun w ↦ by
    rw [← posLogEqLog_5]
    simp [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal]
  simp_rw [h]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

private lemma valuationLogIdentity (y : F) : neZeroUnit y = valuationLog y⁻¹ := by
  simp [neZeroUnit, valuationLog, withZeroLog, isIntegralAdjoin_3, map_inv₀, WithZero.log_inv]

theorem heightLogHeight_7 : NumberFieldValuationLogCondition := by
  intro F _ _ y
  refine ⟨valuationLogBound y, fun _ ↦ ?_⟩
  rw [valuationLogIdentity, ← (by simp [ht, Height.logHeight₁_inv] : ht y⁻¹ = ht y)]
  exact valuationLogBound y⁻¹

end Corollaries.HeightOneSpectrumIsDedekindDomainTheory
