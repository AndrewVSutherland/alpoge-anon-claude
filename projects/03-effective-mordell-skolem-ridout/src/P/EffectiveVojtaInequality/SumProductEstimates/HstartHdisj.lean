module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset IsDedekindDomain NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma nLeValuationIdentity {q : HeightOneSpectrum (𝓞 K)} {n : ℤ} {x y z : K} (hxz : x ≠ z)
    (h₁ : n ≤ valuationIdentity q (x - y)) (h₂ : n ≤ valuationIdentity q (y - z)) : n ≤ valuationIdentity q (x - z) := by
  by_cases hxy : x - y = 0
  · rwa [sub_eq_zero.1 hxy]
  by_cases hyz : y - z = 0
  · rwa [← sub_eq_zero.1 hyz]
  have hSubNeSubNeZero_5 : x - z ≠ 0 := sub_ne_zero.2 hxz
  have hvImpl : ∀ t : K, t ≠ 0 → q.valuation K t ≠ 0 := fun t ht => (Valuation.ne_zero_iff _).2 ht
  have hsum : x - z = (x - y) + (y - z) := by ring
  have hle := (q.valuation K).map_add (x - y) (y - z)
  rw [← hsum] at hle
  unfold valuationIdentity at h₁ h₂ ⊢
  rcases le_max_iff.1 hle with h | h
  · have := (WithZero.log_le_log (hvImpl _ hSubNeSubNeZero_5) (hvImpl _ hxy)).2 h
    omega
  · have := (WithZero.log_le_log (hvImpl _ hSubNeSubNeZero_5) (hvImpl _ hyz)).2 h
    omega

private lemma unfoldInrSubset {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ} {x x' : K}
    (h : ∀ q, n q ≤ valuationIdentity q (x - x') ∧ n q ≤ valuationIdentity q (x' - x)) (q : HeightOneSpectrum (𝓞 K)) :
    existsPresheafStalk P n x q ⊆ existsPresheafStalk P n x' q := by
  unfold existsPresheafStalk
  split_ifs
  · rintro y (rfl | hy)
    · exact Or.inr (h q).1
    · by_cases hyx : y = x'
      · exact Or.inl hyx
      · exact Or.inr (nLeValuationIdentity hyx hy (h q).1)
  · exact subset_rfl

private lemma antisymmEq {P : Finset (HeightOneSpectrum (𝓞 K))} {n : HeightOneSpectrum (𝓞 K) → ℤ}
    {x x' : K} (h : ∀ q, n q ≤ valuationIdentity q (x - x') ∧ n q ≤ valuationIdentity q (x' - x)) : existsPresheafStalk P n x = existsPresheafStalk P n x' :=
  funext fun q => (unfoldInrSubset h q).antisymm (unfoldInrSubset (fun q => (h q).symm) q)

private lemma valuationIdentityIdentity_96 (P : Finset (HeightOneSpectrum (𝓞 K))) (A : Finset K) {a a' : K} (ha : a ∈ A)
    (ha' : a' ∈ A) :
    existsPresheafStalk P (fun q => -∑ p ∈ A ×ˢ A, |valuationIdentity q (p.1 - p.2)|) a =
      existsPresheafStalk P (fun q => -∑ p ∈ A ×ˢ A, |valuationIdentity q (p.1 - p.2)|) a' := by
  refine antisymmEq fun q => ?_
  have key : ∀ p ∈ A ×ˢ A, -∑ p ∈ A ×ˢ A, |valuationIdentity q (p.1 - p.2)| ≤ valuationIdentity q (p.1 - p.2) := fun p hp =>
    (neg_le_neg (single_le_sum (f := fun p : K × K => |valuationIdentity q (p.1 - p.2)|) (fun _ _ => abs_nonneg _) hp)).trans
      (neg_abs_le _)
  exact ⟨key (a, a') (mem_product.2 ⟨ha, ha'⟩), key (a', a) (mem_product.2 ⟨ha', ha⟩)⟩

private lemma rangeIdentityIsAdmissible (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K) (hA : A.Nonempty)
    (n₀ : HeightOneSpectrum (𝓞 K) → ℤ) (setoidInProof_21 : Setoid K) : (MvPolynomialSmallAevalIsLeftData.rangeIdentity_5 A n₀ setoidInProof_21).IsAdmissibleImpl P A C :=
  ⟨subset_rfl, hA, fun _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ _ _ h => h,
    fun _ _ _ _ c _ _ => setoidInProof_21.iseqv.refl c⟩

theorem hstartHdisj : CountNumberFieldCondition := by
  intro hstartInProof hstartInProof_2 boundsInProof η κ R₀ K _ _ P A B C N setoidInProof_21 hη hOneBound_22 hκ hCardBound_13 hR₀ hA hB hC hA0Impl hC0Impl hAN hBN hCNImpl hP _
    hLogLePow_15 hLogBound_38 hstart hAB hAC
  obtain ⟨L, hL, hdisj, hcover, hPowLeJ_5⟩ := hstartInProof_2 hstartInProof (η / 70) κ R₀ K P A B C
    (MvPolynomialSmallAevalIsLeftData.rangeIdentity_5 A (fun q => -∑ p ∈ A ×ˢ A, |valuationIdentity q (p.1 - p.2)|) setoidInProof_21) (by positivity) hκ hCardBound_13 hB hC hP
    (rangeIdentityIsAdmissible P A C hA _ setoidInProof_21)
  by_contra hno
  push Not at hno
  exact boundsInProof hstartInProof η κ R₀ K P A B C N _ setoidInProof_21 L hη hOneBound_22 hκ hCardBound_13 hR₀ hA hB hC hA0Impl hC0Impl hAN hBN hCNImpl hLogLePow_15 hLogBound_38
    hstart hAB hAC (fun a ha a' ha' => valuationIdentityIdentity_96 P A ha ha')
    (fun τ hτ => ⟨(hL τ hτ).1, (hL τ hτ).2.2.2.1, ((hL τ hτ).2.2.2.2.2).resolve_left (hno τ (hL τ hτ).2.2.2.1)⟩)
    hdisj hcover hPowLeJ_5

end Corollaries.SumProduct
