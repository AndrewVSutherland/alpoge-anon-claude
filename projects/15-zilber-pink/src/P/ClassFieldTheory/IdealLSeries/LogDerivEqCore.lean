import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.LSeriesLeFinrank
import P.ClassFieldTheory.ExplicitFormulaBounds.CardValuationSubringCondition
import P.ClassFieldTheory.IdealLSeries.SubmonoidDepEqGamma

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem logDerivEqCore {K : Type} [Field K] [NumberField K] (c : NumberFieldToFunIdealModulusData K)
    {s : ℂ} (hs : 1 < s.re) :
    logDeriv (fun s => c.gammaNrRealPlaces s * c.lSeriesCoeff s) s =
      Core.logLogDeriv 0 (nrRealPlaces K - c.infinitePlaceIsReal.card + nrComplexPlaces K)
        (c.infinitePlaceIsReal.card + nrComplexPlaces K) 1 s - LSeries c.heightOneSpectrumIcc s := by
  have h0 : 0 < s.re := by linarith
  have h1 : 0 < (s + 1).re := by simp; linarith
  have instLogDetMax : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ Gammaℝ z := fun hz => by
    have h := (differentiable_Gammaℝ_inv _).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
    convert h using 1
    funext w
    simp
  have hDifferentiableAtEqBy_5 : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s := by
    have h := (instLogDetMax h1).comp s (differentiableAt_id.add_const (1 : ℂ))
    simpa [Function.comp_def] using h
  have hfunImpl : (fun s => c.gammaNrRealPlaces s * c.lSeriesCoeff s) = fun s =>
      (Gammaℝ s ^ (nrRealPlaces K - c.infinitePlaceIsReal.card + nrComplexPlaces K) *
        Gammaℝ (s + 1) ^ (c.infinitePlaceIsReal.card + nrComplexPlaces K)) * c.lSeriesCoeff s := by
    funext z
    rw [gammaIdentity]
  rw [hfunImpl]
  have hAuxBnd := pow_ne_zero (nrRealPlaces K - c.infinitePlaceIsReal.card + nrComplexPlaces K)
    (Gammaℝ_ne_zero_of_re_pos h0)
  have powBoundInProof_14 := pow_ne_zero (c.infinitePlaceIsReal.card + nrComplexPlaces K) (Gammaℝ_ne_zero_of_re_pos h1)
  have dA := (instLogDetMax h0).pow (nrRealPlaces K - c.infinitePlaceIsReal.card + nrComplexPlaces K)
  have dBImpl := hDifferentiableAtEqBy_5.pow (c.infinitePlaceIsReal.card + nrComplexPlaces K)
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.infinitePlaceIsReal.card +
      nrComplexPlaces K) * Gammaℝ (z + 1) ^ (c.infinitePlaceIsReal.card + nrComplexPlaces K))
      (g := c.lSeriesCoeff) s (mul_ne_zero hAuxBnd powBoundInProof_14) (NumberFieldToFunIdealModulusData.valueNeZero_187 c hs) (dA.mul dBImpl)
      (NumberFieldToFunIdealModulusData.differentiableAtInProof_10 c hs)]
  rw [logDeriv_fun_mul (f := fun z => Gammaℝ z ^ (nrRealPlaces K - c.infinitePlaceIsReal.card +
      nrComplexPlaces K)) (g := fun z => Gammaℝ (z + 1) ^ (c.infinitePlaceIsReal.card + nrComplexPlaces K))
      s hAuxBnd powBoundInProof_14 dA dBImpl, logDeriv_fun_pow (instLogDetMax h0), logDeriv_fun_pow hDifferentiableAtEqBy_5]
  have hB : logDeriv (fun z => Gammaℝ (z + 1)) s = logDeriv Gammaℝ (s + 1) := by
    rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const]
  have hL : logDeriv c.lSeriesCoeff s = -LSeries c.heightOneSpectrumIcc s := by
    rw [logDeriv_apply, ← NumberFieldToFunIdealModulusData.derivEqLSeries c hs, neg_div, neg_neg]
  rw [hB, hL]
  simp [Core.logLogDeriv, sub_eq_add_neg]

end

end IicPrimeCardCondition
end DeductionImpl
