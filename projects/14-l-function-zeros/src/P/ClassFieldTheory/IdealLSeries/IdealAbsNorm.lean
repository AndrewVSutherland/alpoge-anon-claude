import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.MvPolynomial

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def galInProof (hr : NumberFieldIsGaloisCondition) (ψ : Gal(L/K) →* ℂˣ) : NumberFieldToFunIdealModulusData K :=
  (hr K L ψ).choose

variable (K L) in
def submonoidDep : Finset (Gal(L/K) →* ℂˣ) :=
  (Set.finite_univ : (Set.univ : Set (Gal(L/K) →* ℂˣ)).Finite).toFinset

def zModIdentity_42 (hr : NumberFieldIsGaloisCondition) (σ : Gal(L/K)) (n : ℕ) : ℂ :=
  ∑ ψ ∈ submonoidDep K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (galInProof hr ψ).heightOneSpectrumIcc n

open scoped Classical in
def heightOneSpectrumIcc_4 (σ : Gal(L/K)) (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ heightOneSpectrum_4 τ then
      Real.log (Ideal.absNorm v.asIdeal) else 0

def idealAbsNorm_5 (σ : Gal(L/K)) (n : ℕ) : ℕ :=
  {v ∈ heightOneSpectrum_4 σ | Ideal.absNorm v.asIdeal = n}.ncard

end

end IicPrimeCardCondition
end DeductionImpl
