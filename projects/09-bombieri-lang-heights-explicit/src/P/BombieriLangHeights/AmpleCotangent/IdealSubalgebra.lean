module

public import P.BombieriLangHeights.AmpleCotangent.LogCondition
import P.BombieriLangHeights.AmpleCotangent.AsSumSumMem

@[expose] public section

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open MvPolynomial

namespace MvPolynomialIsHomogeneousCondition_57

theorem idealMembership_23 {K : Type} [Field K] {q : ℕ} {α : Type} (ω : α → MvPolynomial (Fin q) K)
    (h : ∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) (j : Fin q) :
    X j ∈ (Ideal.span (Set.range ω)).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
  intro t ht
  have ht0Impl : t = 0 := h t fun a => ht _ (Ideal.subset_span ⟨a, rfl⟩)
  simp [ht0Impl]

theorem coeffConditionGePow {K : Type} [Field K] {q : ℕ} (J : Ideal (MvPolynomial (Fin q) K))
    (h : ∀ j, X j ∈ J.radical) : ∃ k : ℕ, ∀ j, X j ^ k ∈ J := by
  choose k hk using h
  exact ⟨Finset.univ.sup k, fun j => J.pow_mem_of_pow_mem (hk j) (Finset.le_sup (Finset.mem_univ j))⟩

theorem gEqZero_9 {K : Type} [Field K] (g : MvPolynomial (Fin 0) K) (hg : g.IsHomogeneous 1) :
    g = 0 := by
  ext μ
  refine (hg.coeff_eq_zero ?_).trans (by simp)
  rw [Subsingleton.elim μ 0]
  simp

end MvPolynomialIsHomogeneousCondition_57

theorem idealSubalgebra : MvPolynomialIsHomogeneousCondition_57 := by
  intro K _ q m α _ ω _ h
  obtain ⟨k, hk⟩ := MvPolynomialIsHomogeneousCondition_57.coeffConditionGePow _ (MvPolynomialIsHomogeneousCondition_57.idealMembership_23 ω h)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨1, fun g hg => by rw [MvPolynomialIsHomogeneousCondition_57.gEqZero_9 g hg]; exact zero_mem _⟩
  · exact ⟨q * k, AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory.asSumSumMem K q k _ hq hk⟩

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
