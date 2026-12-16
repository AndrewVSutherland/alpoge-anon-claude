import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.IdealLSeries.DedekindZetaExpIdentity
import P.ClassFieldTheory.IdealLSeries.NotMemEmptyIffFalse
import P.ClassFieldTheory.IdealLSeries.DedekindZetaEqSubmonoidDep
import P.ClassFieldTheory.IdealLSeries.SubmonoidDepEqGamma

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem submonoidDepEqMvPolynomial (hFE : NumberFieldDifferentiableCondition_2) (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ)
    (hF1Impl : F 1 = fun s =>
      InfinitePlaceIsDedekindDomainTheory.mvPolynomialInProof_38 hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2))
    (hF : ∀ ψ, ψ ≠ 1 → Differentiable ℂ (F ψ) ∧
      ∀ s : ℂ, 1 < s.re → F ψ s = (galInProof hr ψ).gammaNrRealPlaces s * (galInProof hr ψ).lSeriesCoeff s)
    (s : ℂ) : ∏ ψ ∈ submonoidDep K L, F ψ s = InfinitePlaceIsDedekindDomainTheory.mvPolynomialInProof_38 hFE L s := by
  classical
  have hK0 : |(discr K : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero K)
  have hL0Impl : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero L)
  have hpowImpl : ∀ z : ℂ, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
      (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (z / 2) =
      ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) := by
    intro z
    rw [← Complex.mul_cpow_ofReal_nonneg (abs_nonneg _)
      (div_nonneg (abs_nonneg _) (abs_nonneg _)), ← Complex.ofReal_mul, mul_div_cancel₀ _ hK0]
  have key : ∀ z : ℂ, 1 < z.re → ∏ ψ ∈ submonoidDep K L, F ψ z = InfinitePlaceIsDedekindDomainTheory.mvPolynomialInProof_38 hFE L z := by
    intro z hz
    have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ submonoidDep K L := by simp [submonoidDep]
    have hrestImpl : ∏ ψ ∈ (submonoidDep K L).erase 1, F ψ z = ∏ ψ ∈ (submonoidDep K L).erase 1,
        (galInProof hr ψ).gammaNrRealPlaces z * (galInProof hr ψ).lSeriesCoeff z :=
      Finset.prod_congr rfl (fun ψ hψ => (hF ψ (Finset.ne_of_mem_erase hψ)).2 z hz)
    have honeImpl : F 1 z = z * (z - 1) * ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
        ((galInProof (K := K) (L := L) hr 1).gammaNrRealPlaces z *
          (galInProof (K := K) (L := L) hr 1).lSeriesCoeff z) := by
      rw [hF1Impl]
      simp only
      rw [InfinitePlaceIsDedekindDomainTheory.mvPolynomialEqDiscr hFE K hz, dedekindZetaExpIdentity hr hz, NumberFieldToFunIdealModulusData.gammaNrRealPlaces,
        notMemEmptyIffFalse hr, ← hpowImpl z]
      simp only [Finset.card_empty, Nat.sub_zero, pow_zero, mul_one]
      ring
    rw [← Finset.mul_prod_erase _ _ h1, hrestImpl, honeImpl, mul_assoc,
      Finset.mul_prod_erase _ (fun ψ => (galInProof hr ψ).gammaNrRealPlaces z * (galInProof hr ψ).lSeriesCoeff z) h1,
      Finset.prod_mul_distrib, submonoidDepEqGamma hr hab z, ← dedekindZetaEqSubmonoidDep hr hab hz,
      InfinitePlaceIsDedekindDomainTheory.mvPolynomialEqDiscr hFE L hz]
    ring
  have hdiff : ∀ ψ, Differentiable ℂ (F ψ) := by
    intro ψ
    by_cases h : ψ = 1
    · subst h
      rw [hF1Impl]
      refine (InfinitePlaceIsDedekindDomainTheory.differentiableMvPolynomial hFE K).mul (fun z => ?_)
      refine DifferentiableAt.const_cpow (differentiableAt_id.div_const 2) (Or.inl ?_)
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero hL0Impl hK0)
    · exact (hF ψ h).1
  have hDifferentiableOnStrictBound : Differentiable ℂ (fun z => ∏ ψ ∈ submonoidDep K L, F ψ z) :=
    Differentiable.fun_finsetProd (fun ψ _ => hdiff ψ)
  have hInsertNotMem := InfinitePlaceIsDedekindDomainTheory.differentiableMvPolynomial hFE L
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
  have heq : (fun z => ∏ ψ ∈ submonoidDep K L, F ψ z) =ᶠ[nhds (2 : ℂ)] InfinitePlaceIsDedekindDomainTheory.mvPolynomialInProof_38 hFE L :=
    Filter.eventually_of_mem (hopen.mem_nhds h2) (fun z hz => key z hz)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (fun z _ => hDifferentiableOnStrictBound.analyticAt z) (fun z _ => hInsertNotMem.analyticAt z) isPreconnected_univ
    (Set.mem_univ 2) heq (Set.mem_univ s)

end

end IicPrimeCardCondition
end DeductionImpl
