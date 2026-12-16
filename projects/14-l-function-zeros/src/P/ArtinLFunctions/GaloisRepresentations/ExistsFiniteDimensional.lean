module

public import P.ArtinLFunctions.GaloisRepresentations.CardCharZero
public import P.ArtinLFunctions.GaloisRepresentations.FNeZero
public import P.ArtinLFunctions.GaloisRepresentations.ExistsEquiv

@[expose] public section

namespace ArtinLSeries.RepresentationInvariantsTheory

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem existsFiniteDimensional :
    ∃ (k : ℕ) (E : Fin k → Type) (_ : ∀ j, AddCommGroup (E j)) (_ : ∀ j, Module ℂ (E j))
      (_ : ∀ j, FiniteDimensional ℂ (E j)) (σ : ∀ j, Representation ℂ G (E j)),
      (∀ j, (σ j).IsIrreducible) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), ρ.IsIrreducible → ∃ j, Nonempty (ρ.Equiv (σ j)) := by
  obtain ⟨k, E, i1Impl, i2Impl, i3Impl, σ, hσ, ⟨e⟩⟩ :=
    existsFiniteDimensional_2 (G := G) (Representation.ofMulAction ℂ G G)
  refine ⟨k, E, i1Impl, i2Impl, i3Impl, σ, hσ, ?_⟩
  intro V _ _ _ ρ hρ
  obtain ⟨f, hf⟩ := fNeZero_4 ρ hρ
  refine existsEquiv ρ σ hρ hσ (e.toIntertwiningMap.comp f) ?_
  intro h
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have h1 := congrArg
    (fun φ : Representation.IntertwiningMap ρ (representationInProof σ) => e.symm (φ v)) h
  simpa [Representation.IntertwiningMap.comp_apply,
    Representation.Equiv.symm_apply_apply] using h1

end

end ArtinLSeries.RepresentationInvariantsTheory
