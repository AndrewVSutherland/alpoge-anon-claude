import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.IdealLSeries.MvPolynomial
import P.ClassFieldTheory.IdealLSeries.LogBound
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm
import P.ClassFieldTheory.IdealLSeries.HeightOneSpectrum

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem heightOneSpectrumIdentity_3 (hr : NumberFieldIsGaloisCondition) (σ : Gal(L/K)) (n : ℕ) :
    zModIdentity_42 hr σ n = ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * submonoidDepStarRingEnd hr σ v k else 0 := by
  classical
  set S := (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumBound (K := K) n).toFinset with hS
  have key : ∀ g : HeightOneSpectrum (𝓞 K) → ℕ → ℂ,
      (∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then g v k else 0) =
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then g v k else 0 := by
    intro g
    apply finsum_eq_sum_of_support_subset
    intro v hvImpl
    rw [Function.mem_support] at hvImpl
    obtain ⟨k, hk, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvImpl
    have hknImpl : Ideal.absNorm v.asIdeal ^ k = n := by
      by_contra h
      exact hNeInProof (by simp [h])
    have hk1Impl : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    rw [hS, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← hknImpl]
    exact Nat.le_self_pow hk1Impl _
  have e1 : ∀ ψ ∈ submonoidDep K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (galInProof hr ψ).heightOneSpectrumIcc n =
      (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then
          (galInProof hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)
        else 0 := by
    intro ψ _
    congr 1
    have h := key (fun v k ↦
      (galInProof hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
    beta_reduce at h
    exact h
  have e2 := key (fun v k ↦ (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * submonoidDepStarRingEnd hr σ v k)
  beta_reduce at e2
  rw [e2]
  unfold zModIdentity_42
  rw [Finset.sum_congr rfl e1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h
  · simp only [submonoidDepStarRingEnd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ ↦ by ring
  · simp

end

end IicPrimeCardCondition
end DeductionImpl
