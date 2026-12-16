module
public import P.EllipticGaloisImages.ProductFormula.NumberFieldPrimeCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

variable {L : Type} [Field L] [NumberField L]

private lemma withZeroIdentity_3 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  lift x to Multiplicative ℤ using hx
  rfl

theorem logPos_4 (v : HeightOneSpectrum (𝓞 L)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) := by
  exact Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem logEqPlaceOrder {x : L} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 L)) :
    log (FinitePlace.mk v x) = -(vAdd v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hvImpl : v.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hvImpl, NNReal.coe_zpow, Real.log_zpow,
    withZeroIdentity_3, vAdd, Int.cast_neg, neg_neg, NNReal.coe_natCast]

theorem logEqMax (x : L) (v : HeightOneSpectrum (𝓞 L)) :
    log⁺ (FinitePlace.mk v x) =
      max 0 (-(vAdd v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vAdd]
  · change max 0 (log (FinitePlace.mk v x)) = _
    rw [logEqPlaceOrder hx v,
      max_mul_of_nonneg _ _ (logPos_4 v).le, zero_mul]

theorem finitePlaceEqHeightOneSpectrum (f : FinitePlace L → ℝ) :
    ∑ᶠ w : FinitePlace L, f w = ∑ᶠ v : HeightOneSpectrum (𝓞 L), f (FinitePlace.mk v) :=
  (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm).symm

end Corollaries
