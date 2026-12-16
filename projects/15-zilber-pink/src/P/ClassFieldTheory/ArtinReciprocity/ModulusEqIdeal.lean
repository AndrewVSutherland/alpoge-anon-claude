import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.NormEqOne

namespace DeductionImpl

namespace ArtinReciprocity

namespace NumberFieldFinrankCondition_12

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open scoped Classical in
theorem modulusEqIdeal (χ : Gal(M/K) →* ℂˣ) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (hspanImpl : ∀ a : 𝓞 K, a ≠ 0 → a - 1 ∈ m →
      uniqueFactorizationMonoidInProof_2 K M χ (Ideal.span {a}) =
        ∏ v ∈ infinitePlaceIsReal_2 K M, modulusInProof (embedding_of_isReal v.2 (a : K))) :
    ∃ c : NumberFieldToFunIdealModulusData K, c.modulus = m ∧ c.infinitePlaceIsReal = infinitePlaceIsReal_2 K M ∧
      ∀ I : Ideal (𝓞 K), c.toFun I = if I ≠ ⊥ ∧ IsCoprime I m then uniqueFactorizationMonoidInProof_2 K M χ I else 0 := by
  classical
  have hvalImpl : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → uniqueFactorizationMonoidInProof_2 K M χ I ≠ 0 := by
    intro I _ _ h
    have := normEqOne_28 (K := K) (M := M) χ I
    rw [h, norm_zero] at this
    exact zero_ne_one this
  refine ⟨{
    toFun := fun I => if I ≠ ⊥ ∧ IsCoprime I m then uniqueFactorizationMonoidInProof_2 K M χ I else 0
    modulus := m
    infinitePlaceIsReal := infinitePlaceIsReal_2 K M
    hModulusNeBot := hm
    map_top := ?_
    map_mul := ?_
    norm_le_one := ?_
    eq_zero_iff := ?_
    map_span := ?_ }, rfl, rfl, fun I => rfl⟩
  · have h1 : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := top_ne_bot
    have h2 : IsCoprime (⊤ : Ideal (𝓞 K)) m := by
      rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    simp only [ne_eq, h1, not_false_eq_true, h2, and_self, ite_true]
    exact topEqOne χ
  · intro I J
    by_cases hI : I = ⊥
    · subst hI; simp
    by_cases hJImpl : J = ⊥
    · subst hJImpl; simp
    have hIJ : I * J ≠ ⊥ := by
      intro h
      rcases Ideal.mul_eq_bot.mp h with h | h
      · exact hI h
      · exact hJImpl h
    by_cases hCIdentity_3 : IsCoprime I m
    · by_cases hcJ : IsCoprime J m
      · have hc : IsCoprime (I * J) m := IsCoprime.mul_left hCIdentity_3 hcJ
        simp only [ne_eq, hI, hJImpl, hIJ, not_false_eq_true, hCIdentity_3, hcJ, hc, and_self, ite_true]
        exact mulIdentity_87 χ hI hJImpl
      · have hc : ¬ IsCoprime (I * J) m := fun h => hcJ (IsCoprime.of_mul_left_right h)
        simp [hJImpl, hcJ, hc]
    · have hc : ¬ IsCoprime (I * J) m := fun h => hCIdentity_3 (IsCoprime.of_mul_left_left h)
      simp [hI, hCIdentity_3, hc]
  · intro I
    split_ifs
    · exact (normEqOne_28 χ I).le
    · simp
  · intro I hI
    by_cases hc : IsCoprime I m
    · simp only [ne_eq, hI, not_false_eq_true, hc, and_self, ite_true, not_true_eq_false,
        iff_false]
      exact hvalImpl I hI hc
    · simp [hI, hc]
  · intro a ha ham
    have hI : Ideal.span {a} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact ha
    have hc : IsCoprime (Ideal.span {a}) m := by
      rw [Ideal.isCoprime_iff_sup_eq]
      rw [Ideal.eq_top_iff_one]
      have h1 : a ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)
      have h2 : a - 1 ∈ Ideal.span {a} ⊔ m := Ideal.mem_sup_right ham
      have := Submodule.sub_mem _ h1 h2
      simpa using this
    simp only [ne_eq, hI, not_false_eq_true, hc, and_self, ite_true]
    exact hspanImpl a ha ham

end

end NumberFieldFinrankCondition_12

end ArtinReciprocity

end DeductionImpl
