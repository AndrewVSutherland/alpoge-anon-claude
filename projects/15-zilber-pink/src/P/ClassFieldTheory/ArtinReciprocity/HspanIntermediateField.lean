import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.ArtinReciprocity.NormEqOne
import P.ClassFieldTheory.ArtinReciprocity.GalIntermediateField
import P.ClassFieldTheory.ArtinReciprocity.AlgEquivMemUnder
import P.ClassFieldTheory.ArtinReciprocity.ValuationBoundIdentity
import P.ClassFieldTheory.ArtinReciprocity.InertiaIffUnder
import P.ClassFieldTheory.ArtinReciprocity.IntermediateFieldIff
import P.ClassFieldTheory.ArtinReciprocity.ModulusEqIdeal

namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

theorem hspanIntermediateField
    (h : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
      [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ), Function.Injective ψ → IdealIsMaximalCondition_4 K M ψ) :
    NumberFieldIsGaloisCondition := by
  intro K L _ _ _ _ _ _ ψ
  classical
  obtain ⟨m, hm, isDedekindDomainHeightOneSpectrum_8, hspanImpl⟩ :=
    h K (NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ) (NumberFieldFinrankCondition_12.galIntermediateField_2 ψ) (NumberFieldFinrankCondition_12.injectiveInProof_48 ψ)
  obtain ⟨c, hcmImpl, hcrImpl, hc⟩ := NumberFieldFinrankCondition_12.modulusEqIdeal (NumberFieldFinrankCondition_12.galIntermediateField_2 ψ) hm hspanImpl
  refine ⟨c, ?_, ?_⟩
  · intro Q _ σ hσ
    have hpu : (Q.under (𝓞 (NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ))).under (𝓞 K) = Q.under (𝓞 K) :=
      Ideal.under_under (A := 𝓞 K) (B := 𝓞 (NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ)) Q
    have hp : (Q.under (𝓞 K)).IsMaximal := inferInstance
    have hp0 : Q.under (𝓞 K) ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
    rw [hc]
    by_cases hI : ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1
    · rw [if_pos hI]
      have hbot := (NumberFieldFinrankCondition_12.inertiaIffUnder ψ Q).1 hI
      have hnr : ¬ IdealIsMaximalCondition K (NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, NumberFieldFinrankCondition_12.underIffInertia]
        exact not_not.2 hbot
      have hnle : ¬ m ≤ Q.under (𝓞 K) := fun hle => hnr ((isDedekindDomainHeightOneSpectrum_8 _ hp).1 hle)
      have hcop : IsCoprime (Q.under (𝓞 K)) m := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hNeInProof
        exact hnle (le_sup_right.trans (hp.eq_of_le hNeInProof le_sup_left).ge)
      rw [if_pos ⟨hp0, hcop⟩, valuationBoundIdentity_6 _ hp hp0]
      have hfr := NumberFieldFinrankCondition_12.valuationBoundIdentity_31 (K := K) (M := NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ) (NumberFieldFinrankCondition_12.galIntermediateField_2 ψ)
        (Q := Q.under (𝓞 (NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ)))
        (τ := AlgEquiv.restrictNormalHom (NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ) σ) (by rwa [hpu])
        (NumberFieldFinrankCondition_12.isArithFrobAtAlgEquiv (NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ) hσ)
      rw [hpu] at hfr
      rw [hfr, NumberFieldFinrankCondition_12.algEquivIdentity]
    · rw [if_neg hI]
      have hr : IdealIsMaximalCondition K (NumberFieldFinrankCondition_12.intermediateFieldInProof_25 ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, NumberFieldFinrankCondition_12.underIffInertia]
        exact fun hb => hI ((NumberFieldFinrankCondition_12.inertiaIffUnder ψ Q).2 hb)
      have hle := (isDedekindDomainHeightOneSpectrum_8 _ hp).2 hr
      rw [if_neg]
      rintro ⟨-, hcop⟩
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
      exact hp.ne_top hcop
  · intro v φ τ hφ hτ
    rw [hcrImpl]
    exact NumberFieldFinrankCondition_12.intermediateFieldIff_5 ψ v φ τ hφ hτ

end ArtinReciprocity

end DeductionImpl
