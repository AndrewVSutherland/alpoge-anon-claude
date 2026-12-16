import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.QuotientCarrierEqIsCoprime
import P.ClassFieldTheory.IdealLSeries.MvPolynomial

namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

open scoped Classical in
theorem quotientCarrierEqIsDedekindDomain (hm : m ≠ ⊥) [Finite (QuotientCarrier K M m)] (n : ℕ) :
    ∑ᶠ χ : QuotientCarrier K M m →* ℂˣ, (toFunArithmeticFunction hm χ).heightOneSpectrumIcc n =
      ∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
            IdealIsCoprimeCondition K M m (v.asIdeal ^ k) ⊤ then
          (Nat.card (QuotientCarrier K M m) : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0 := by
  have : IsCancelMul (QuotientCarrier K M m) := isCancelMulQuotientCarrier K M m
  have : Finite (QuotientCarrier K M m →* ℂˣ) := dualNumberPerm
  let : Fintype (QuotientCarrier K M m →* ℂˣ) := Fintype.ofFinite _
  have hfin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      Ideal.absNorm v.asIdeal ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).preimage
      (fun a _ b _ h => IsDedekindDomain.HeightOneSpectrum.ext h)
  set S := hfin.toFinset with hS
  have hsupp : ∀ (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v k, f v k ≠ 0 → Ideal.absNorm v.asIdeal ^ k = n) →
      (Function.support fun v => ∑ k ∈ Finset.Icc 1 n, f v k) ⊆ (S : Set _) := by
    intro f hf v hvImpl
    rw [Function.mem_support] at hvImpl
    obtain ⟨k, hk, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvImpl
    have hk1Impl : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have heq := hf v k hNeInProof
    rw [hS, Set.Finite.coe_toFinset]
    show Ideal.absNorm v.asIdeal ≤ n
    rw [← heq]
    exact Nat.le_self_pow (by omega) _
  have hL : ∀ χ : QuotientCarrier K M m →* ℂˣ, (toFunArithmeticFunction hm χ).heightOneSpectrumIcc n =
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
        (toFunArithmeticFunction hm χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)
          else 0 := by
    intro χ
    unfold NumberFieldToFunIdealModulusData.heightOneSpectrumIcc
    exact finsum_eq_sum_of_support_subset _
      (hsupp _ (fun v k h => by by_contra h'; exact h (by simp [h'])))
  rw [finsum_eq_sum_of_support_subset _
    (hsupp _ (fun v k h => by by_contra h'; exact h (by simp [h'])))]
  rw [finsum_eq_sum_of_fintype]
  rw [Finset.sum_congr rfl (fun χ _ => hL χ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1Impl : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hYIdentity_2 := quotientCarrierEqIsCoprime (M := M) hm v k hk1Impl
  rw [finsum_eq_sum_of_fintype] at hYIdentity_2
  by_cases hA : Ideal.absNorm v.asIdeal ^ k = n
  · simp only [hA, ↓reduceIte, true_and]
    rw [← Finset.sum_mul, hYIdentity_2]
    split_ifs <;> simp
  · simp [hA]

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
