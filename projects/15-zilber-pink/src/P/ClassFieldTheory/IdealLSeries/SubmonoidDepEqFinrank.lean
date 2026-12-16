import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.ExplicitFormulaBounds.CardValuationSubringCondition
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.IdealLSeries.LSeriesLeFinrank
import P.ClassFieldTheory.IdealLSeries.AckMembershipIdentity
import P.ClassFieldTheory.IdealLSeries.CoreMvPolynomial
import P.ClassFieldTheory.IdealLSeries.DiscrCastNeZeroEq
import P.ClassFieldTheory.IdealLSeries.DedekindZetaExpIdentity
import P.ClassFieldTheory.IdealLSeries.NotSubgroupGal
import P.ClassFieldTheory.IdealLSeries.LogDerivEqCore
import P.ClassFieldTheory.IdealLSeries.MulIdentity
import P.ClassFieldTheory.IdealLSeries.CoreGtMvPolynomial
import P.ClassFieldTheory.IdealLSeries.SubmonoidDepEqMvPolynomial

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField IsDedekindDomain NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

open scoped Classical in
theorem submonoidDepEqFinrank (hFE : NumberFieldDifferentiableCondition_2) (hopenInProof : NumberFieldDifferentiableCondition_3) (hhk : NumberFieldDifferentiableCondition)
    (hordImpl : NumberFieldDifferentiableCondition_4) (hr : NumberFieldIsGaloisCondition) (hab : ∀ a b : Gal(L/K), a * b = b * a) :
    ∃ (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ) (a b : (Gal(L/K) →* ℂˣ) → ℕ),
      (∀ ψ ∈ submonoidDep K L, Core.DifferentiableExpCondition_3 (F ψ) (galInProof hr ψ).heightOneSpectrumIcc
        (if ψ = 1 then 1 else 0) (a ψ) (b ψ) (if ψ = 1 then |(discr L : ℝ)| else 1)) ∧
      (∀ ψ, a ψ + b ψ = Module.finrank ℚ K) ∧
      Core.CardValuationSubringCondition (fun s => ∏ ψ ∈ submonoidDep K L, F ψ s) := by
  classical
  have hex : ∀ ψ : Gal(L/K) →* ℂˣ, ψ ≠ 1 → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
      ∀ s : ℂ, 1 < s.re → F s = (galInProof hr ψ).gammaNrRealPlaces s * (galInProof hr ψ).lSeriesCoeff s :=
    fun ψ hψ => mulIdentity_798 hhk hordImpl _ (notSubgroupGal hr hab hψ)
  let hcoordEach : ℂ → ℂ := fun s =>
    InfinitePlaceIsDedekindDomainTheory.mvPolynomialInProof_38 hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2)
  let G : (Gal(L/K) →* ℂˣ) → ℂ → ℂ := fun ψ => if h : ψ = 1 then hcoordEach else (hex ψ h).choose
  have hG1Impl : G 1 = hcoordEach := by simp [G]
  have hDetEqMatrix_2 : ∀ ψ (h : ψ ≠ 1), G ψ = (hex ψ h).choose := fun ψ h => by simp [G, h]
  have hprodImpl : ∀ s, ∏ ψ ∈ submonoidDep K L, G ψ s = InfinitePlaceIsDedekindDomainTheory.mvPolynomialInProof_38 hFE L s :=
    submonoidDepEqMvPolynomial hFE hr hab G hG1Impl (fun ψ h => by
      rw [hDetEqMatrix_2 ψ h]; exact ⟨(hex ψ h).choose_spec.1, (hex ψ h).choose_spec.2.2⟩)
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hcard : ∀ c : NumberFieldToFunIdealModulusData K, c.infinitePlaceIsReal.card ≤ nrRealPlaces K := fun c =>
    (Finset.card_le_univ _).trans_eq rfl
  refine ⟨G, fun ψ => if ψ = 1 then nrRealPlaces K + nrComplexPlaces K else
      nrRealPlaces K - (galInProof hr ψ).infinitePlaceIsReal.card + nrComplexPlaces K,
    fun ψ => if ψ = 1 then nrComplexPlaces K else
      (galInProof hr ψ).infinitePlaceIsReal.card + nrComplexPlaces K, ?_, ?_, ?_⟩
  · intro ψ hψ
    by_cases h : ψ = 1
    · subst h
      simp only [ite_true]
      rw [hG1Impl]
      have hc : (galInProof hr (1 : Gal(L/K) →* ℂˣ)).heightOneSpectrumIcc =
          fun n => (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n : ℂ) := funext (unfoldOfRealHom hr)
      rw [hc]
      exact coreGtMvPolynomial hopenInProof hFE hordImpl K L
    · simp only [h, ite_false]
      rw [hDetEqMatrix_2 ψ h]
      obtain ⟨hd, hValuationIdentityIdentity, heq⟩ := (hex ψ h).choose_spec
      refine ⟨hd, hValuationIdentityIdentity, ?_, le_refl 1, ?_, ?_⟩
      · intro s hs
        have h0 : InfinitePlaceIsDedekindDomainTheory.mvPolynomialInProof_38 hFE L s = 0 := by
          rw [← hprodImpl s]
          exact Finset.prod_eq_zero hψ (by rw [hDetEqMatrix_2 ψ h]; exact hs)
        exact InfinitePlaceIsDedekindDomainTheory.discrCastNeZeroEq hopenInProof hFE L h0
      · intro n
        have h1 := NumberFieldToFunIdealModulusData.normBoundInProof_48 (galInProof hr ψ) n
        have h2 := InfinitePlaceIsDedekindDomainTheory.finrankBound_17 (K := K) n
        have hsum : nrRealPlaces K - (galInProof hr ψ).infinitePlaceIsReal.card + nrComplexPlaces K +
            ((galInProof hr ψ).infinitePlaceIsReal.card + nrComplexPlaces K) = Module.finrank ℚ K := by
          have := hcard (galInProof hr ψ); omega
        rw [hsum]
        exact h1.trans h2
      · intro s hs
        have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have logHeightLeFinrank : (hex ψ h).choose =ᶠ[nhds s]
            fun z => (galInProof hr ψ).gammaNrRealPlaces z * (galInProof hr ψ).lSeriesCoeff z :=
          Filter.eventually_of_mem (hopen.mem_nhds hs) (fun z hz => heq z hz)
        have hl : logDeriv (hex ψ h).choose s =
            logDeriv (fun z => (galInProof hr ψ).gammaNrRealPlaces z * (galInProof hr ψ).lSeriesCoeff z) s := by
          simp only [logDeriv_apply, logHeightLeFinrank.deriv_eq, logHeightLeFinrank.eq_of_nhds]
        rw [hl]
        exact logDerivEqCore (galInProof hr ψ) hs
  · intro ψ
    by_cases h : ψ = 1
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false]
      have := hcard (galInProof hr ψ); omega
  · intro s
    simp only [hprodImpl]
    exact InfinitePlaceIsDedekindDomainTheory.coreMvPolynomial_2 hFE L s

end

end IicPrimeCardCondition
end DeductionImpl
