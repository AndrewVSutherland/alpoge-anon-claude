import P.ShafarevichVarieties.HarmonicForms.CompletionCompletion
import P.ShafarevichVarieties.HarmonicForms.NormBound

set_option autoImplicit false

namespace ProjectiveVarieties.Hodge

theorem packIsoMap : GrpOverSubmoduleCondition → MatrixCondition_5 → ContinuousOnRepCondition := by
  intro condInrFilterGt tr B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fr packInProof j
  have T := fun t ht => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t ht) F.completionCondition (F.iso t ht) (fr t ht) packInProof).2.2.2.2.2.2.1 j
  have K := fun t ht => (condInrFilterGt (S t) (P t) (F.pack t ht).1).2.2.2.2
  refine matrixCondition_9.mvPolynomialEqSubtype O P₀.σ (fun t => depInProof_6 (e t) (e' t) (P t).σ) _ (b₀ j) F.cont
    (fun s hs => ⟨_, sq_nonneg _, matrixCondition_9.normBoundInProof_7 P₀.σ (P s).σ (e s) (e' s) (F.iso s hs).right (F.iso s hs).Q (K s hs).1⟩) fun s hs t ht => ?_
  obtain ⟨_, _, -, h1⟩ := (T t ht).1
  obtain ⟨_, h2, h3⟩ := (T s hs).2 _ (K s hs).2.1
  exact matrixCondition_9.supportIdentity P₀.d P₀.σ F.completionCondition.1.hEqInProof_9 h1 h2 h3

end ProjectiveVarieties.Hodge
