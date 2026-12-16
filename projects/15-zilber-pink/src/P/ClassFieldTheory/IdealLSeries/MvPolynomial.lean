import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition

namespace DeductionImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace NumberFieldToFunIdealModulusData

variable {K : Type*} [Field K] [NumberField K]

noncomputable def heightOneSpectrumIcc (c : NumberFieldToFunIdealModulusData K) (n : ℕ) : ℂ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then
      c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0

variable (K) in
def ackMembership : NumberFieldToFunIdealModulusData K where
  toFun _ := 1
  modulus := ⊤
  infinitePlaceIsReal := ∅
  hModulusNeBot := top_ne_bot
  map_top := rfl
  map_mul _ _ := (mul_one 1).symm
  norm_le_one _ := by simp
  eq_zero_iff I _ := by
    simp only [one_ne_zero, false_iff, not_not]
    exact Ideal.isCoprime_iff_sup_eq.mpr (by simp)
  map_span _ _ _ := by simp

end NumberFieldToFunIdealModulusData

namespace InfinitePlaceIsDedekindDomainTheory

noncomputable def heightOneSpectrumIcc_2 (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

noncomputable def mvPolynomialInProof_38 (hFE : NumberFieldDifferentiableCondition_2) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  (hFE K).choose

variable (hFE : NumberFieldDifferentiableCondition_2) (K : Type) [Field K] [NumberField K]

theorem differentiableMvPolynomial : Differentiable ℂ (mvPolynomialInProof_38 hFE K) :=
  (hFE K).choose_spec.1

theorem mvPolynomialIdentity_98 (s : ℂ) : mvPolynomialInProof_38 hFE K (1 - s) = mvPolynomialInProof_38 hFE K s :=
  (hFE K).choose_spec.2.1 s

theorem mvPolynomialEqDiscr {s : ℂ} (hs : 1 < s.re) : mvPolynomialInProof_38 hFE K s = s * (s - 1) *
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
      Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s :=
  (hFE K).choose_spec.2.2 s hs

end InfinitePlaceIsDedekindDomainTheory

end DeductionImpl
