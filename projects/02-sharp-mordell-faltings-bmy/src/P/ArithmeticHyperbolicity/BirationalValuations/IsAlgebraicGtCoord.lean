import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace Arithmetic.BombieriLang.HwxValNegTheory

theorem intermediateFieldInProof_51 {k F : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]
    (hk : (⊤ : IntermediateField ℚ k).FG) (hF : (⊤ : IntermediateField k F).FG) :
    (⊤ : IntermediateField ℚ F).FG := by
  rw [IntermediateField.fg_top_iff] at hk hF ⊢
  exact Algebra.EssFiniteType.comp ℚ k F

theorem existsIsTranscendenceBasis_4 {F : Type} [Field F] [CharZero F]
    (hF : (⊤ : IntermediateField ℚ F).FG) :
    ∃ (r : ℕ) (t : Fin r → F), IsTranscendenceBasis ℚ t := by
  obtain ⟨s, hs⟩ := hF
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (s : Set F)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, htsImpl, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (s : Set F)
  have := (s.finite_toSet.subset htsImpl).fintype
  exact ⟨Fintype.card t, _, ht.comp_equiv (Fintype.equivFin t).symm⟩

theorem isAlgebraicGtCoord {F : Type} [Field F] [CharZero F] {r : ℕ} {t : Fin r → F}
    (ht : IsTranscendenceBasis ℚ t) (a : F) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range t)) a :=
  ht.isAlgebraic_field.isAlgebraic a

end Arithmetic.BombieriLang.HwxValNegTheory
