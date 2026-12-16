module
public import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCompletionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.TangentFormHeights.CompletionCondition

open MvPolynomial

private lemma gEqZero_9 {K : Type} [Field K] {g : MvPolynomial (Fin 0) K}
    (hg : g.IsHomogeneous 1) : g = 0 := by
  by_contra hNeInProof
  have h := hg.totalDegree hNeInProof
  rw [eq_C_of_isEmpty g, totalDegree_C] at h
  exact absurd h (by decide)

theorem idealZeroMem : ArithmeticCompletionCondition := by
  intro m ι K _ _ _ f _ _ g hg
  rw [gEqZero_9 hg]
  exact Ideal.zero_mem _

end Arithmetic.TangentFormHeights.CompletionCondition
