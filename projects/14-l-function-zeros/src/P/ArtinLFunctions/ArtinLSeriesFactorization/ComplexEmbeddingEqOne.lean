module

public import P.ArtinLFunctions.ArtinLSeriesFactorization.ArtinLSeriesCondition

@[expose] public section

namespace ArtinLSeries.FiniteDimensionalSubalgebraCondition

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem complexEmbeddingEqOne : ∃ (φ : M →+* ℂ) (τ : Gal(M/ℚ)), ComplexEmbedding.IsConj φ τ ∧ τ * τ = 1 := by
  obtain ⟨φ⟩ : Nonempty (M →+* ℂ) := inferInstance
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
  have h : ComplexEmbedding.IsConj φ σ.symm := hσ.symm
  refine ⟨φ, σ.symm, h, ?_⟩
  ext x
  simpa [AlgEquiv.mul_apply] using ComplexEmbedding.isConj_apply_apply h x

end ArtinLSeries.FiniteDimensionalSubalgebraCondition
