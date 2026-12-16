import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.DerivativeValuationBounds.PolynomialIdentity
set_option autoImplicit false

namespace UniformBounds.UnreachableTacticUnusedTacticTheory
open GT

theorem aevalIdentity_5 (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (add : UniformBounds.GeneralTypeIntermediateField_2) : UniformBounds.IntermediateFieldGeneralType := by
  classical
  intro k L _ _ _ _ ι _ W h
  let _ := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, GeneralType k (s.sup W : IntermediateField k L) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact ⟨(intermediateFieldIff_3 _).2 IntermediateField.fg_bot, 0, Fin.elim0, Fin.elim0, 1, 1, isTranscendenceBasisEmpty, Subsingleton.elim _ _, one_pos,
        one_ne_zero, fun O _ _ => ⟨1, Fin.elim0, by simp⟩, fun i => i.elim0⟩
    | insert i s _ ih =>
      rw [Finset.sup_insert]
      obtain ⟨_, _, j, f, a⟩ := polynomialIdentity_2 (W i) (s.sup W) ((intermediateFieldIff_3 _).1 (h i).1) ((intermediateFieldIff_3 _).1 ih.1)
      exact add k (W i) _ (h i) (sub k (W i) _ _ j ih f a)
  rw [← Finset.sup_univ_eq_iSup]
  exact key _

end UniformBounds.UnreachableTacticUnusedTacticTheory
