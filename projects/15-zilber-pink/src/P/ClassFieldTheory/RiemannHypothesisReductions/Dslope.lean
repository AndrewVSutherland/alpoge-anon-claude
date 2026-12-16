import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.IdealLSeries.MvPolynomial

namespace DeductionImpl

namespace SchemeSettingImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

open scoped Classical in
noncomputable def heightOneSpectrumIcc_3 (N : ℕ) (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if (N : 𝓞 K) ∈ v.asIdeal ∧ Ideal.absNorm v.asIdeal ^ k = n then
      Real.log (Ideal.absNorm v.asIdeal) else 0

open scoped Classical in
noncomputable def heightOneSpectrumAsIdeal_2 (N : ℕ) (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if (N : 𝓞 K) ∈ v.asIdeal then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1

noncomputable def mvPolynomialDiscr (hFE : NumberFieldDifferentiableCondition_2) (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  InfinitePlaceIsDedekindDomainTheory.mvPolynomialInProof_38 hFE K s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
    (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

noncomputable def dslopeInProof (hFE : NumberFieldDifferentiableCondition_2) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  dslope (mvPolynomialDiscr hFE K) 0

end SchemeSettingImpl

end DeductionImpl
