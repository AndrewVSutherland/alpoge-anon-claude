module
public import P.DiophantineApplications.CrossRatioHeights.ComputableRangeCondition

@[expose] public section

namespace Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl

namespace ComputableRangeCondition_2

theorem computableGtRange_14 {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable₂ fun δ n => ∑ d' ∈ Finset.range n, B δ d' := by
  have hstepImpl : Computable₂ fun (a : ℕ × ℕ) (p : ℕ × ℕ) => p.2 + B a.1 p.1 :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hB.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  have hrec := Computable.nat_rec Computable.snd (Computable.const 0) hstepImpl
  refine (hrec.of_eq fun a => ?_ : Computable fun a : ℕ × ℕ => ∑ d' ∈ Finset.range a.2, B a.1 d')
  obtain ⟨δ, n⟩ := a
  induction n with
  | zero => simp
  | succ n ih => simp only [Finset.sum_range_succ] at ih ⊢; rw [← ih]

end ComputableRangeCondition_2

open ComputableRangeCondition_2 in
theorem computableRange_6 : ComputableRangeCondition_2 := by
  intro B hB
  have hS := computableGtRange_14 hB
  have h : Computable₂ fun δ d : ℕ => 2 * δ + 3 + ∑ d' ∈ Finset.range (d + 1), B δ d' :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.fst) (Computable.const 3))
      (hS.comp Computable.fst (Primrec.succ.to_comp.comp Computable.snd))
  exact h.of_eq fun _ => rfl

end Arithmetic.PreperiodicPoints.ExplicitInequalitiesImpl
