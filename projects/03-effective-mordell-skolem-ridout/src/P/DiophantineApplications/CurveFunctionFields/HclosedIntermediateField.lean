module
public import P.DiophantineApplications.CurveFunctionFields.PlaneModel

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open IntermediateField

namespace IdealMvPolynomialCondition_26
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem intermediateFieldInProof_41 (t : K) [FiniteDimensional F⟮t⟯ K] :
    (⊤ : IntermediateField F K).FG := by
  have : Algebra.EssFiniteType F F⟮t⟯ :=
    IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_singleton t))
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.comp F F⟮t⟯ K
  exact fg_top F K

theorem trdegEqOne_2 (t : K) (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] :
    Algebra.trdeg F K = 1 := by
  have hb : IsTranscendenceBasis F ![t] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr ht, ?_⟩
    have hr : Set.range ![t] = {t} := by simp
    rw [hr, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

end IdealMvPolynomialCondition_26

open IdealMvPolynomialCondition_26 in
theorem hclosedIntermediateField : IdealMvPolynomialCondition_26 := by
  intro F K _ _ _ h
  obtain ⟨⟨t, ht, hfin⟩, hclosed⟩ := h
  exact ⟨intermediateFieldInProof_41 t, trdegEqOne_2 t ht, fun x hx => hclosed x hx⟩

end Arithmetic.CurveFunctionFields
