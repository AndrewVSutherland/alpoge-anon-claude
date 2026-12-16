module
public import P.SerreUniformityBounds.ModularFormValueBounds.CorollariesCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.MvPolynomialIsHomogeneousCondition_7.BelowCondition

open IsDedekindDomain NumberField

namespace NumberFieldHeightOneSpectrum_50

variable {F : Type} [Field F] [NumberField F]

theorem corollariesEqAssociates (v : HeightOneSpectrum (𝓞 F)) {r : 𝓞 F} (hr : r ≠ 0) :
    Corollaries.vAdd v (algebraMap (𝓞 F) F r) =
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors := by
  unfold Corollaries.vAdd
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg v hr,
    WithZero.log_exp, neg_neg]

theorem asIdealLiesOver_3 (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (hvImpl : v.valuation F (p : F) < 1) : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hmem : ((p : ℤ) : 𝓞 F) ∈ v.asIdeal := by
    have h := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) v (p : 𝓞 F)).1
      (by simpa using hvImpl)
    simpa using h
  exact (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr hmem

end NumberFieldHeightOneSpectrum_50

open NumberFieldHeightOneSpectrum_50 in
theorem neZeroHspan : NumberFieldHeightOneSpectrum_50 := by
  intro F _ _ v p hp hvImpl
  have hIsLocalRingEqBy := asIdealLiesOver_3 v hp hvImpl
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hspanImpl : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have hmapImpl : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) = Ideal.span {(p : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have hpF : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := by simp
  rw [hpF, corollariesEqAssociates v hp0, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hspanImpl,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count (by rw [hmapImpl]; simpa [Ideal.span_singleton_eq_bot] using hp0) v.isPrime v.ne_bot,
    hmapImpl, Ideal.count_associates_factors_eq ?_ v.isPrime v.ne_bot]
  · simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hp0

end Arithmetic.MvPolynomialIsHomogeneousCondition_7.BelowCondition
