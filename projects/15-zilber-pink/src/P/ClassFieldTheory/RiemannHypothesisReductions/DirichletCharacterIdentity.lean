import Mathlib
import P.ClassFieldTheory.RiemannHypothesisReductions.Dslope
import P.ClassFieldTheory.RiemannHypothesisReductions.IsPrimePowIdeal
import P.ClassFieldTheory.RiemannHypothesisReductions.PowEqOrderOf
import P.ClassFieldTheory.RiemannHypothesisReductions.DirichletCharacterEqOrderOf

namespace DeductionImpl

namespace SchemeSettingImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem dirichletCharacterIdentity (n : ℕ) :
    (InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n : ℂ) =
      ∑ χ : DirichletCharacter ℂ N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) +
        (heightOneSpectrumIcc_3 N K n : ℂ) := by
  classical
  rw [← Finset.sum_mul]
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hn
    have hk1Impl : 1 ≤ k := hk
    have hΛ : ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [dirichletCharacterEqOrderOf (N := N) hp hk1Impl]
    by_cases coprimeCard : p ∣ N
    · have key : InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K (p ^ k) = heightOneSpectrumIcc_3 N K (p ^ k) := by
        unfold InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 heightOneSpectrumIcc_3
        refine finsum_congr fun v => Finset.sum_congr rfl fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        by_cases h : Ideal.absNorm v.asIdeal ^ j = p ^ k
        · have hpvImpl := asIdealMembership_2 v hp hj1 h
          have aevalInProof_81 : (N : 𝓞 K) ∈ v.asIdeal := by
            obtain ⟨m, hm⟩ := coprimeCard
            rw [hm, Nat.cast_mul]
            exact Ideal.mul_mem_right _ _ hpvImpl
          rw [if_pos h, if_pos ⟨aevalInProof_81, h⟩]
        · rw [if_neg h, if_neg (fun h' => h h'.2)]
      rw [if_neg (fun h => h.1 coprimeCard), zero_mul, zero_add, key]
    · have hUnivGtGood : heightOneSpectrumIcc_3 N K (p ^ k) = 0 := by
        unfold heightOneSpectrumIcc_3
        refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        rw [if_neg]
        rintro ⟨aevalInProof_81, h⟩
        exact asIdealNotMem_6 v (asIdealMembership_2 v hp hj1 h)
          ((Nat.Prime.coprime_iff_not_dvd hp).2 coprimeCard) aevalInProof_81
      rw [hUnivGtGood, powEqOrderOf (N := N) (K := K) hp coprimeCard hk1Impl, hΛ]
      by_cases ho : orderOf (p : ZMod N) ∣ k
      · rw [if_pos ho, if_pos ⟨coprimeCard, ho⟩]
        push_cast
        ring
      · rw [if_neg ho, if_neg (fun h => ho h.2)]
        push_cast
        ring
  · have hΛ : ArithmeticFunction.vonMangoldt n = 0 :=
      ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hn
    have hK : InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2 K n = 0 := by
      unfold InfinitePlaceIsDedekindDomainTheory.heightOneSpectrumIcc_2
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      intro h
      exact hn (h ▸ isPrimePowIdeal v hj1)
    have hUnivGtGood : heightOneSpectrumIcc_3 N K n = 0 := by
      unfold heightOneSpectrumIcc_3
      refine finsum_eq_zero_of_forall_eq_zero fun v => Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rw [if_neg]
      rintro ⟨-, h⟩
      exact hn (h ▸ isPrimePowIdeal v hj1)
    rw [hK, hUnivGtGood, hΛ]
    simp

end SchemeSettingImpl

end DeductionImpl
