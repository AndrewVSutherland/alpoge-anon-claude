module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2
public import P.EffectiveVojtaInequality.SumProductEstimates.ComapAlgebraMap
public import P.EffectiveVojtaInequality.SumProductEstimates.HeightEqFinrank

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Real NumberField IsDedekindDomain Module
open scoped Classical

theorem sizeBound : CharZeroTrdegCondition_2 := by
  intro K K' _ _ _ _ φ S
  let _ : Algebra K' K := φ.toAlgebra
  have hφ : ∀ x, φ x = algebraMap K' K x := fun _ => rfl
  obtain ⟨u, e, f, he, hf, hordImpl, hnorm, hsurj, hsum⟩ := CharZeroTrdegCondition_2.UnderDefUnderNeBotTheory.valuationIdentityLeFinrank_3 K' K
  have hdegImpl : (finrank ℚ K : ℝ) = finrank K' K * finrank ℚ K' := by
    rw [← Module.finrank_mul_finrank ℚ K' K]; push_cast; ring
  have hd' : (0 : ℝ) < finrank ℚ K' := by exact_mod_cast Module.finrank_pos
  have hd : (0 : ℝ) < finrank K' K := by exact_mod_cast Module.finrank_pos
  have differentiableOnEqExp : ∀ {L : Type} [Field L] [NumberField L] (p : HeightOneSpectrum (𝓞 L)), 0 ≤ normFinrank p :=
    fun p => Real.log_natCast_nonneg _
  refine ⟨fun x => ?_, S.image u, ?_, fun x => ?_, fun x hx hS p hp => ?_⟩
  · simp only [affineHeightImpl, hφ, CharZeroTrdegCondition_2.InstFintypeElemIdealPrimesOverTheory.heightEqFinrank_3, hdegImpl]
    field_simp
  · have h1 : ∑ p ∈ S.image u, normFinrank p ≤ ∑ q ∈ S, normFinrank q := by
      refine (Finset.sum_image_le_of_nonneg fun p _ => differentiableOnEqExp p).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [hnorm q]
      have : (1 : ℝ) ≤ f q := by exact_mod_cast hf q
      nlinarith [differentiableOnEqExp (u q)]
    have h0 : 0 ≤ ∑ p ∈ S.image u, normFinrank p := Finset.sum_nonneg fun p _ => differentiableOnEqExp p
    rw [div_le_iff₀ hd']
    have : (1 : ℝ) ≤ finrank ℚ K' := by exact_mod_cast Module.finrank_pos
    nlinarith
  · set g : HeightOneSpectrum (𝓞 K') → ℝ := fun p => (max 0 (valuationIdentity p x) : ℝ) * normFinrank p with hg
    have hg0 : ∀ p, 0 ≤ g p := fun p => mul_nonneg (le_max_left _ _) (differentiableOnEqExp p)
    have htermImpl : ∀ q ∈ S, (max 0 (valuationIdentity q (φ x)) : ℝ) * normFinrank q = (e q * f q : ℕ) * g (u q) := by
      intro q _
      rw [hφ, hordImpl, hnorm]
      have hm : max 0 ((e q : ℝ) * valuationIdentity (u q) x) = e q * max 0 (valuationIdentity (u q) x : ℝ) := by
        rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
      simp only [hg, Int.cast_mul, Int.cast_natCast, hm, Nat.cast_mul]
      ring
    have hmainImpl : ∑ q ∈ S, (max 0 (valuationIdentity q (φ x)) : ℝ) * normFinrank q ≤
        finrank K' K * ∑ p ∈ S.image u, g p := by
      rw [Finset.sum_congr rfl htermImpl,
        ← Finset.sum_fiberwise_of_maps_to (g := u) (t := S.image u) (fun q hq => Finset.mem_image_of_mem u hq),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have hSLeUniv : ∀ q ∈ S.filter (fun q => u q = p), ((e q * f q : ℕ) : ℝ) * g (u q) = (e q * f q : ℕ) * g p := by
        intro q hq; rw [(Finset.mem_filter.1 hq).2]
      rw [Finset.sum_congr rfl hSLeUniv, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hg0 p)
      exact_mod_cast hsum p _ fun q hq => (Finset.mem_filter.1 hq).2
    rw [hdegImpl, div_le_div_iff₀ (by positivity) hd']
    calc (∑ q ∈ S, (max 0 (valuationIdentity q (φ x)) : ℝ) * normFinrank q) * finrank ℚ K'
        ≤ (finrank K' K * ∑ p ∈ S.image u, g p) * finrank ℚ K' :=
          mul_le_mul_of_nonneg_right hmainImpl hd'.le
      _ = (∑ p ∈ S.image u, g p) * (finrank K' K * finrank ℚ K') := by ring
  · obtain ⟨q, rfl⟩ := hsurj p
    have hq : q ∉ S := fun h => hp (Finset.mem_image_of_mem u h)
    have := hS q hq
    rw [hφ, hordImpl] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast (he q).ne')
    · exact h

end Corollaries.SumProduct
