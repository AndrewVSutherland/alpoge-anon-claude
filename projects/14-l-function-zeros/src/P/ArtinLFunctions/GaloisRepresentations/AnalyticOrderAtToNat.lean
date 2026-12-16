module

public import P.ArtinLFunctions.GaloisRepresentations.NumberFieldIsGaloisCondition
public import P.ArtinLFunctions.GaloisRepresentations.FinrankInvariants
public import P.ArtinLFunctions.GaloisRepresentations.ExistsFinrankInvariants
public import P.ArtinLFunctions.GaloisRepresentations.AnalyticOrderAtNeTop
public import P.ArtinLFunctions.GaloisRepresentations.ArtinLSeriesUniv
public import P.ArtinLFunctions.GaloisRepresentations.ProdInvariants
public import P.ArtinLFunctions.GaloisRepresentations.FiniteDimensionalEqFinrank
public import P.ArtinLFunctions.GaloisRepresentations.Isomorphic
public import P.ArtinLFunctions.GaloisRepresentations.OfMulActionMonoidAlgebra

@[expose] public section

namespace ArtinLSeries.RepresentationInvariantsTheory

noncomputable section

open NumberField IsDedekindDomain

theorem analyticOrderAtToNat (h : RegularizedArtinHolomorphy) : NumberFieldIsGaloisCondition_39 := by
  intro K L _ _ _ _ _ _ s₀ _
  classical
  let N : FiniteDimensionalRepresentation (L ≃ₐ[K] L) := fun V _ _ _ ρ =>
    (analyticOrderAt (Classical.choose (existsFinrankInvariants h ρ)) s₀).toNat
  have hN : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[K] L) V) (f : ℂ → ℂ),
      DifferentiableExpCondition_5 (isCyclotomicExtensionGalEquivZMod ρ) (Module.finrank ℂ ρ.invariants) f →
        analyticOrderAt f s₀ = (N V ρ : ℕ∞) := by
    intro V _ _ _ ρ f hf
    have h1 := Classical.choose_spec (existsFinrankInvariants h ρ)
    rw [fEqG_26 hf h1]
    exact (ENat.coe_toNat (analyticOrderAtNeTop h1 s₀)).symm
  have haddImpl : FiniteDimensionalRepresentation_2 N := by
    refine ⟨?_, ?_⟩
    · intro V V' _ _ _ _ _ _ ρ ρ' ⟨e⟩
      obtain ⟨hc, hm⟩ := finrankIdentity_31 ρ ρ' e
      have key : ∀ f, DifferentiableExpCondition_5 (isCyclotomicExtensionGalEquivZMod ρ) (Module.finrank ℂ ρ.invariants) f →
          DifferentiableExpCondition_5 (isCyclotomicExtensionGalEquivZMod ρ') (Module.finrank ℂ ρ'.invariants) f := fun f hf => by
        rw [hc, hm] at hf
        exact hf
      have h2 := hN V' ρ' _ (key _ (Classical.choose_spec (existsFinrankInvariants h ρ)))
      change (analyticOrderAt (Classical.choose (existsFinrankInvariants h ρ)) s₀).toNat = N V' ρ'
      rw [h2, ENat.toNat_coe]
    · intro V W _ _ _ _ _ _ ρ σ
      have h1 := Classical.choose_spec (existsFinrankInvariants h ρ)
      have h2 := Classical.choose_spec (existsFinrankInvariants h σ)
      obtain ⟨hc, hm⟩ := prodEqFinrank ρ σ
      have h3 : DifferentiableExpCondition_5 (isCyclotomicExtensionGalEquivZMod (ρ.prod σ)) (Module.finrank ℂ (ρ.prod σ).invariants)
          (Classical.choose (existsFinrankInvariants h ρ) * Classical.choose (existsFinrankInvariants h σ)) := by
        rw [hc, hm]
        exact artinLSeriesUniv h1 h2
      have h4 := hN (V × W) (ρ.prod σ) _ h3
      rw [analyticOrderAt_mul (h1.1.analyticAt s₀) (h2.1.analyticAt s₀), hN V ρ _ h1,
        hN W σ _ h2] at h4
      exact_mod_cast h4.symm
  obtain ⟨W, _, _, _, τ, hτ⟩ := finiteDimensionalEqFinrank_4 haddImpl
  refine ⟨W, inferInstance, inferInstance, inferInstance, τ, ?_, ?_⟩
  · intro V _ _ _ ρ P hP f hf hprodImpl
    rw [hN V ρ f (finrankInvariants ρ P hP f hf hprodImpl), hτ]
  · intro M Z hZImpl homogeneousInProof_4
    rw [hN _ _ Z (representationEquivFixingSubgroup M Z hZImpl homogeneousInProof_4), hτ, finrankIdentity_45]

end

end ArtinLSeries.RepresentationInvariantsTheory
