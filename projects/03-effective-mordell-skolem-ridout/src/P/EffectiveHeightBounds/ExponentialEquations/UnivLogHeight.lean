module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition
public import P.EffectiveHeightBounds.LinearRecurrences.HeightIdentity
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace Arithmetic.Roth.Subspace

open Height

private theorem logHeightCons {K : Type} [Field K] [NumberField K] {m : ℕ}
    (x : Fin m → K) (i : Fin m) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (m + 1) → K) := by
  have h : (![x i, 1] : Fin 2 → K) = (Fin.cons 1 x : Fin (m + 1) → K) ∘ ![i.succ, 0] := by
    ext j
    fin_cases j <;> rfl
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

private theorem logHeightLeFinrank_56 {K : Type} [Field K] [NumberField K] {m : ℕ}
    (x : Fin m → K) (i : Fin m) :
    logHeight₁ (x i) ≤ (Module.finrank ℚ K : ℝ) * formHeight x := by
  have hNeInProof : (Fin.cons 1 x : Fin (m + 1) → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [formHeight, heightIdentity_3.2 K _ _ hNeInProof, mul_div_cancel₀ _ hd.ne']
  exact logHeightCons x i

theorem univLogHeight : NumberFieldFormHeightCondition_6 := by
  intro K _ _ m B
  have hfin : (Set.univ.pi fun _ : Fin m =>
      {t : K | logHeight₁ t ≤ (Module.finrank ℚ K : ℝ) * B}).Finite :=
    Set.Finite.pi fun _ => NumberField.finite_setOfPred_logHeight₁_le K _
  refine hfin.subset fun x hx i _ => ?_
  have hd : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  exact (logHeightLeFinrank_56 x i).trans (mul_le_mul_of_nonneg_left hx hd)

end Arithmetic.Roth.Subspace
