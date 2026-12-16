module
public import P.EffectiveHeightBounds.FormHeights.AlgebraMap3
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth6

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {K : Type} [Field K]

private theorem consInProof_28 (f : K → ℝ) {n : ℕ} (α : Fin n → K) (l : Fin n) :
    ⨆ k : Fin (1 + 1), f ((Fin.cons 1 ![α l] : Fin (1 + 1) → K) k) ≤
      ⨆ k : Fin (n + 1), f ((Fin.cons 1 α : Fin (n + 1) → K) k) := by
  have hb := (Set.finite_range fun k : Fin (n + 1) => f ((Fin.cons 1 α : Fin (n + 1) → K) k)).bddAbove
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun k' => ?_) k
  · exact le_ciSup_of_le hb 0 (by simp)
  · refine Fin.cases ?_ (fun j => j.elim0) k'
    exact le_ciSup_of_le hb l.succ (by simp)

theorem consInProof_5 : NumberFieldFormHeightCondition_5 := by
  intro K _ _ n α l
  exact formHeightBound_2 _ _ (fun w => consInProof_28 (fun y => w y) α l)
    (fun v => consInProof_28 (fun y => v y) α l)

end Arithmetic.Roth.Subspace
