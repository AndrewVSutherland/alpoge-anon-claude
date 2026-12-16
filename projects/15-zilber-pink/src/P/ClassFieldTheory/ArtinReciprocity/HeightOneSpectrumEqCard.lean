import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ExplicitFormulaBounds.IsGreatestIsSquare
import P.ClassFieldTheory.ArtinReciprocity.InertiaIffRamificationIdx

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem heightOneSpectrumEqCard (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K))
    (hvImpl : v ∈ heightOneSpectrum_4 σ) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal}.ncard * orderOf σ =
      Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
  classical
  obtain ⟨LatticeSubmoduleCondition, hIdealExistsMaximalIdealLiesOverOf_2, hOrderTop_6, hMemCentralizerSingletonIff, hMemCentralizerSingletonIff_2⟩ := hvImpl
  have : LatticeSubmoduleCondition.IsPrime := hIdealExistsMaximalIdealLiesOverOf_2.isPrime
  have hEvalNeMapZero_3 : LatticeSubmoduleCondition ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [← hOrderTop_6, h]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
  have hBotDistinct_5 : ∀ g : Gal(L/K), g • LatticeSubmoduleCondition ≠ ⊥ := by
    intro g h
    apply hEvalNeMapZero_3
    have h' := congrArg (fun I : Ideal (𝓞 L) => g⁻¹ • I) h
    simpa using h'
  have hSubgroupIdentity_11 : Subgroup.zpowers σ ≤ Subgroup.centralizer ({σ} : Set Gal(L/K)) :=
    (Subgroup.zpowers_le).mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have key : HeightOneSpectrum.asIdeal ''
      {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal ∧
        Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal} =
      MulAction.orbit (Subgroup.centralizer ({σ} : Set Gal(L/K))) LatticeSubmoduleCondition := by
    ext I
    constructor
    · rintro ⟨Q, ⟨comapAlgebraMap_11, hMvPolynomialIdentity_15, hMap_298⟩, rfl⟩
      obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K)
        LatticeSubmoduleCondition Q.asIdeal (by rw [hOrderTop_6, comapAlgebraMap_11])
      have h1 := hMemCentralizerSingletonIff_2.conj g
      rw [← hg] at h1
      have h2 : g * σ * g⁻¹ = σ := mulInvMemInertiaSubgroupEq hMvPolynomialIdentity_15 h1 hMap_298
      have hValueEqZero_21 : g ∈ Subgroup.centralizer ({σ} : Set Gal(L/K)) := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        calc g * σ = g * σ * g⁻¹ * g := by group
          _ = σ * g := by rw [h2]
      exact ⟨⟨g, hValueEqZero_21⟩, hg.symm⟩
    · rintro ⟨⟨g, hValueEqZero_21⟩, rfl⟩
      have hc : g * σ * g⁻¹ = σ := by
        rw [Subgroup.mem_centralizer_singleton_iff.mp hValueEqZero_21, mul_inv_cancel_right]
      refine ⟨⟨g • LatticeSubmoduleCondition, inferInstance, hBotDistinct_5 g⟩, ⟨?_, ?_, ?_⟩, rfl⟩
      · change (g • LatticeSubmoduleCondition).under (𝓞 K) = v.asIdeal
        rw [Ideal.under_smul]
        exact hOrderTop_6
      · change (g • LatticeSubmoduleCondition).inertia Gal(L/K) = ⊥
        rw [Ideal.inertia_smul, hMemCentralizerSingletonIff, Subgroup.map_bot]
      · change IsArithFrobAt (𝓞 K) σ (g • LatticeSubmoduleCondition)
        have h3 := hMemCentralizerSingletonIff_2.conj g
        rwa [hc] at h3
  have hstab : MulAction.stabilizer (Subgroup.centralizer ({σ} : Set Gal(L/K))) LatticeSubmoduleCondition =
      (Subgroup.zpowers σ).subgroupOf (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
    ext g
    rw [Subgroup.mem_subgroupOf, ← mulActionEqSubgroup hMemCentralizerSingletonIff hMemCentralizerSingletonIff_2, MulAction.mem_stabilizer_iff,
      MulAction.mem_stabilizer_iff]
    rfl
  rw [← Set.ncard_image_of_injective _ HeightOneSpectrum.asIdeal_injective, key,
    ← MulAction.index_stabilizer, hstab, ← Nat.card_zpowers,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSubgroupIdentity_11).toEquiv, Subgroup.index_mul_card]

end

end IicPrimeCardCondition
end DeductionImpl
