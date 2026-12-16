import Mathlib
import P.ClassFieldTheory.RiemannHypothesisReductions.Dslope
import P.ClassFieldTheory.RiemannHypothesisReductions.IsPrimePowIdeal
import P.ClassFieldTheory.RiemannHypothesisReductions.IdealEqOrderOf
import P.ClassFieldTheory.RiemannHypothesisReductions.HeightOneSpectrumEqTotient

namespace DeductionImpl

namespace SchemeSettingImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem powEqOrderOf {p k : ℕ} (hp : p.Prime) (coprimeCard : ¬ p ∣ N)
    (hk : 1 ≤ k) :
    InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K (p ^ k) =
      if orderOf (p : ZMod N) ∣ k then (N.totient : ℝ) * Real.log p else 0 := by
  classical
  have hcard := heightOneSpectrumEqTotient (K := K) hp coprimeCard
  set f := orderOf (p : ZMod N) with hf
  have coeffInProof_52 : 0 < N.totient := Nat.totient_pos.mpr (NeZero.pos N)
  have rEqZero : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, mul_zero] at hcard; omega
    · exact h
  have hS : Set.Finite {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal} := by
    apply Set.finite_of_ncard_ne_zero
    intro h0
    rw [h0, zero_mul] at hcard
    omega
  have hinner : ∀ v : HeightOneSpectrum (𝓞 K),
      (∑ j ∈ Finset.Icc 1 (p ^ k), if Ideal.absNorm v.asIdeal ^ j = p ^ k then
        Real.log (Ideal.absNorm v.asIdeal) else 0) =
        if (p : 𝓞 K) ∈ v.asIdeal then (if f ∣ k then (f : ℝ) * Real.log p else 0) else 0 := by
    intro v
    by_cases hvImpl : (p : 𝓞 K) ∈ v.asIdeal
    · rw [if_pos hvImpl]
      have hN : Ideal.absNorm v.asIdeal = p ^ f := idealEqOrderOf v hp coprimeCard hvImpl
      rw [hN]
      have key : ∀ j, (p ^ f) ^ j = p ^ k ↔ f * j = k := fun j => by
        rw [← pow_mul]; exact (Nat.pow_right_injective hp.two_le).eq_iff
      simp_rw [key]
      split_ifs with hfkImpl
      · obtain ⟨m, rfl⟩ := hfkImpl
        have hm : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h | h
          · rw [h, mul_zero] at hk; omega
          · exact h
        rw [Finset.sum_eq_single m]
        · rw [if_pos rfl]; push_cast; rw [Real.log_pow]
        · intro j _ hj
          rw [if_neg]
          intro h
          exact hj (Nat.eq_of_mul_eq_mul_left rEqZero h)
        · intro hm'
          exfalso
          apply hm'
          rw [Finset.mem_Icc]
          refine ⟨hm, ?_⟩
          calc m ≤ p ^ m := (Nat.lt_pow_self hp.one_lt).le
            _ ≤ p ^ (f * m) := Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_left m rEqZero)
      · apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        intro h
        exact hfkImpl ⟨j, h.symm⟩
    · rw [if_neg hvImpl]
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      intro h
      exact hvImpl (asIdealMembership_2 v hp (Finset.mem_Icc.mp hj).1 h)
  rw [InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2, finsum_congr hinner]
  rw [finsum_eq_sum_of_support_subset (s := hS.toFinset)]
  · rw [Finset.sum_congr rfl (g := fun _ => if f ∣ k then (f : ℝ) * Real.log p else 0)
      (fun v hvImpl => if_pos (show (p : 𝓞 K) ∈ v.asIdeal from (Set.Finite.mem_toFinset hS).mp hvImpl))]
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hS]
    split_ifs with hfkImpl
    · rw [← mul_assoc]
      have hc : (({v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}.ncard : ℕ) : ℝ) * (f : ℝ) =
          (N.totient : ℝ) := by exact_mod_cast hcard
      rw [hc]
    · simp
  · intro v hvImpl
    rw [Function.mem_support] at hvImpl
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hvImpl (if_neg h)


end SchemeSettingImpl

end DeductionImpl
