module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real

variable {F : Type} [Field F] [NumberField F]

private theorem vAddEqZero_2 (v : HeightOneSpectrum (𝓞 F)) : vAdd v (0 : F) = 0 := by
  simp [vAdd]

private theorem logPos_4 (v : HeightOneSpectrum (𝓞 F)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) :=
  log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

private theorem finitePlaceEqIdeal_2 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-vAdd v x) := by
  obtain ⟨a, ha⟩ : ∃ a, v.valuation F x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  rw [FinitePlace.norm_embedding', ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [vAdd, ha, WithZero.log_exp, neg_neg]
  rfl

private theorem logEqVAdd_3 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    log ‖FinitePlace.embedding v x‖ = -((vAdd v x : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  rw [finitePlaceEqIdeal_2 v hx, log_zpow]
  push_cast
  ring

private theorem logEqMax_8 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    log⁺ ‖FinitePlace.embedding v x‖ =
      max (-(vAdd v x : ℝ)) 0 * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vAddEqZero_2]
  rw [posLog, logEqVAdd_3 v hx, max_mul_of_nonneg _ _ (logPos_4 v).le, zero_mul,
    max_comm, neg_mul]

private theorem finitePlaceEqHeightOneSpectrum (f : ℝ → ℝ) (x : F) :
    ∑ᶠ w : FinitePlace F, f (w x) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), f ‖FinitePlace.embedding v x‖ :=
  (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm).symm

private theorem infinitePlaceIdentity_2 (g : InfinitePlace F → ℝ) :
    ∑ w : InfinitePlace F, w.mult * g w = ∑ σ : F →+* ℂ, g (InfinitePlace.mk σ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
    InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]

private theorem finitePlaceEqLog {x : F} (hx : x ≠ 0) :
    ∑ᶠ w : FinitePlace F, log (w x) = -log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← log_finprod fun w => FinitePlace.pos_iff.mpr hx, FinitePlace.prod_eq_inv_abs_norm hx]
  push_cast
  exact log_inv _

private theorem logIdentity_161 {x : F} (hx : x ≠ 0) :
    ∑ σ : F →+* ℂ, log ‖σ x‖ = log |(Algebra.norm ℚ x : ℝ)| := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm,
    log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne']
  simp only [log_pow, infinitePlaceIdentity_2 fun w => log (w x), InfinitePlace.apply]

theorem eqOrNeFinitePlace : NumberFieldHeightOneSpectrum_6 := by
  intro F _ _ x
  refine ⟨?_, fun hx => ?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp [vAddEqZero_2]
    refine ((FinitePlace.hasFiniteMulSupport hx).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v hvImpl => ?_
    change ‖FinitePlace.embedding v x‖ ≠ 1
    rw [finitePlaceEqIdeal_2 v hx, Ne, zpow_eq_one_iff_right₀ (by positivity)
      (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'), neg_eq_zero]
    exact hvImpl
  · have h := finitePlaceEqLog hx
    rw [finitePlaceEqHeightOneSpectrum log x, finsum_congr fun v => logEqVAdd_3 v hx,
      finsum_neg_distrib, neg_inj] at h
    rw [h, logIdentity_161 hx]
  · rw [NumberField.logHeight₁_eq, finitePlaceEqHeightOneSpectrum posLog x,
      infinitePlaceIdentity_2 fun w => log⁺ (w x), add_comm,
      finsum_congr (logEqMax_8 · x)]
    simp only [InfinitePlace.apply, posLog_eq_log_max_one (norm_nonneg _)]

end Corollaries
