import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.IsDedekindDomainHeightOneSpectrum
import P.ClassFieldTheory.ArtinReciprocity.RelNormSpanSingletonMulSpanSingleton

namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

variable (K M m) in
theorem topNeBotIdealSubset : isDedekindDomainHeightOneSpectrum_2 K M m ⊆ isDedekindDomainHeightOneSpectrum_4 K M m := by
  rintro v ⟨hvm, Q, hQ, comapAlgebraMap_11⟩
  refine ⟨hvm, 1, 1, ⊤, Q, oneNeZeroInProof_4 m, oneNeZeroInProof_4 m, top_ne_bot, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.relNorm_bot] at comapAlgebraMap_11
    exact v.ne_bot comapAlgebraMap_11.symm
  · rw [Ideal.isCoprime_iff_sup_eq]
    exact top_sup_eq _
  · rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hNeInProof
    have hle : m.map (algebraMap (𝓞 K) (𝓞 M)) ≤ Q := by
      have := hQ.eq_of_le hNeInProof le_sup_left
      rw [this]
      exact le_sup_right
    have hm : m ≤ Q.comap (algebraMap (𝓞 K) (𝓞 M)) := Ideal.map_le_iff_le_comap.mp hle
    have hvImpl : v.asIdeal ≤ Q.comap (algebraMap (𝓞 K) (𝓞 M)) := by
      rw [← comapAlgebraMap_11]
      exact Ideal.relNorm_le_comap (𝓞 K) Q
    have htop : v.asIdeal ⊔ m = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hvm
    have hc : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = ⊤ := by
      rw [eq_top_iff, ← htop]
      exact sup_le hvImpl hm
    exact hQ.ne_top (Ideal.comap_eq_top_iff.mp hc)
  · rw [Ideal.span_singleton_one, Ideal.relNorm_top, comapAlgebraMap_11]
    simp

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
