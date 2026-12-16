module

public import P.ArtinLFunctions.GaloisRepresentations.Representation2
public import P.ArtinLFunctions.GaloisRepresentations.FinrankInvariants

@[expose] public section

namespace ArtinLSeries.RepresentationInvariantsTheory

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem existsFinrankInvariants (h : RegularizedArtinHolomorphy) [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    ∃ f : ℂ → ℂ, DifferentiableExpCondition_5 (isCyclotomicExtensionGalEquivZMod ρ) (Module.finrank ℂ ρ.invariants) f := by
  obtain ⟨hex, hallImpl⟩ := h K L V ρ
  choose P hP using hex
  obtain ⟨f, hfd, hprodImpl⟩ := hallImpl P hP
  exact ⟨f, finrankInvariants ρ P hP f hfd hprodImpl⟩

end

end ArtinLSeries.RepresentationInvariantsTheory
