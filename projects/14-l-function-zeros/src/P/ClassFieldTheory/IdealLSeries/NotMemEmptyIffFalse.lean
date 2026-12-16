import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.IdealLSeries.IdealAbsNorm

namespace DeductionImpl
namespace IicPrimeCardCondition

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem algebraMapEqEmbedding (v : {v : InfinitePlace K // v.IsReal}) :
    ∃ (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding ∧ ComplexEmbedding.IsConj φ τ := by
  let castAddEqEval : K →+* ℂ := v.1.embedding
  have h1 : (ComplexEmbedding.lift L castAddEqEval).comp (algebraMap K L) = castAddEqEval :=
    ComplexEmbedding.lift_comp_algebraMap L castAddEqEval
  have hRealEqTrue : ComplexEmbedding.conjugate castAddEqEval = castAddEqEval :=
    ComplexEmbedding.isReal_iff.mp (isReal_iff.mp v.2)
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift L castAddEqEval)).comp (algebraMap K L) =
      (ComplexEmbedding.lift L castAddEqEval).comp (algebraMap K L) := by
    rw [ComplexEmbedding.conjugate_comp, h1, hRealEqTrue]
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K)
    (ComplexEmbedding.lift L castAddEqEval) (ComplexEmbedding.conjugate (ComplexEmbedding.lift L castAddEqEval)) h2.symm
  exact ⟨ComplexEmbedding.lift L castAddEqEval, σ.symm, h1, hσ.symm⟩

theorem iffUnfold_2 (hr : NumberFieldIsGaloisCondition) (ψ : Gal(L/K) →* ℂˣ)
    (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K))
    (hφ : φ.comp (algebraMap K L) = v.1.embedding) (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ (galInProof hr ψ).infinitePlaceIsReal ↔ ψ τ ≠ 1 := by
  unfold galInProof
  exact (hr K L ψ).choose_spec.2 v φ τ hφ hτ

theorem notMemEmptyIffFalse (hr : NumberFieldIsGaloisCondition) :
    (galInProof (K := K) (L := L) hr 1).infinitePlaceIsReal = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  obtain ⟨φ, τ, hφ, hτ⟩ := algebraMapEqEmbedding (L := L) v
  rw [iffUnfold_2 hr 1 v φ τ hφ hτ]
  simp

end

end IicPrimeCardCondition
end DeductionImpl
