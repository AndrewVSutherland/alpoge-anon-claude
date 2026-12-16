import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.AlgebraMapGalCondition
import P.ClassFieldTheory.ArtinReciprocity.IsMaximalEqPow

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem monoidHomIdealEq [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ χ' : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → ¬ ArtinReciprocity.IdealIsMaximalCondition K L p →
      χ (ArtinReciprocity.valuationBound_3 K L p) = χ' (ArtinReciprocity.valuationBound_3 K L p)) : χ = χ' := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨q, hq, hcop, isDedekindDomainHeightOneSpectrum_8, u, hu, isIntegralInProof_184⟩ := ArtinReciprocity.isMaximalEqPow hab g ha
  have hna : ¬ a ≤ q := by
    intro hle
    have h1 : q ⊔ a = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
    rw [sup_eq_left.mpr hle] at h1
    exact hq.ne_top h1
  have key := h q hq hna isDedekindDomainHeightOneSpectrum_8
  rw [isIntegralInProof_184] at key
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hu
  rw [← hm, map_pow χ, map_pow χ', key]

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition
