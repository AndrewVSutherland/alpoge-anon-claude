module

public import P.ArtinLFunctions.GaloisRepresentations.Representation2
public import P.ArtinLFunctions.GaloisRepresentations.HasProdGtIdeal

@[expose] public section

namespace ArtinLSeries.RepresentationInvariantsTheory

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem finrankInvariants [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, IsEulerFactor ρ v (P v)) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hprodImpl : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)) :
    DifferentiableExpCondition_5 (isCyclotomicExtensionGalEquivZMod ρ) (Module.finrank ℂ ρ.invariants) f := by
  refine ⟨hf, fun s hs => ?_⟩
  have h2 := (hprodImpl s hs).unique (GalIsDedekindDomainTheory.hasProdGtIdeal ρ P hP hs)
  have hNeInProof : (s - 1) ^ Module.finrank ℂ ρ.invariants ≠ 0 := by
    refine pow_ne_zero _ (sub_ne_zero.mpr fun h => ?_)
    rw [h] at hs
    simp at hs
  rwa [div_eq_iff hNeInProof] at h2

end

end ArtinLSeries.RepresentationInvariantsTheory
