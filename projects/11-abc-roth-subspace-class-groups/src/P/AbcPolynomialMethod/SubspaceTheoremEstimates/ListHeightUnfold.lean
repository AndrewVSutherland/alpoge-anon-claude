import P.EffectiveHeightBounds.FormHeights.Kappa40
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem unfoldInProof_12 (n : ℕ) (r : Fin (n + 1)) (j : Fin n) :
    succInProof (K := K) n r j = 0 ∨ succInProof (K := K) n r j = 1 := by
  unfold succInProof
  split_ifs <;> simp

omit [NumberField K] in
private theorem oneIdentity_176 (w : InfinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : infiniteNorm w (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold infiniteNorm
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem oneIdentity_175 (v : FinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : finiteNorm v (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold finiteNorm
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem formHeightInProof_7 (n : ℕ) (r : Fin (n + 1)) : formHeight (succInProof (K := K) n r) = 0 := by
  unfold formHeight affineHeight relativeLogHeight
  simp [oneIdentity_176 _ _ (unfoldInProof_12 (K := K) n r),
    oneIdentity_175 _ _ (unfoldInProof_12 (K := K) n r)]

theorem listHeightUnfold : NumberFieldSuccCondition := by
  intro K _ _ n
  have h : listHeight (succInProof (K := K) n) = 0 := by
    unfold listHeight
    simp [formHeightInProof_7]
  unfold listHeightLog
  rw [h, add_zero]

end ExplicitBounds.SubspaceTheorem
