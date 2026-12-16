module

public import P.BombieriLangHeights.SearchProcedures.SearchProcedure

@[expose] public section

namespace Arithmetic.V.SchemeSetting

private lemma computableGtFind (hc : PrimrecComputableCondition) (h : RangeFindCondition) :
    Computable fun i => Nat.find (h i) := by
  refine (Partrec.rfind hc.to_comp.partrec₂).of_eq_tot fun i => ?_
  refine Nat.mem_rfind.2 ⟨?_, fun hm => ?_⟩
  · simpa using Nat.find_spec (h i)
  · simpa using Nat.find_min (h i) hm

private lemma computableGtRange_7 (hc : PrimrecComputableCondition) (h : RangeFindCondition) :
    Computable fun g : ℕ => ∑ i ∈ Finset.range g, Nat.find (h i) := by
  have hstepImpl : Computable₂ fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + Nat.find (h p.1) :=
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      ((computableGtFind hc h).comp (Computable.fst.comp Computable.snd))).to₂
  refine (Computable.nat_rec Computable.id (Computable.const 0) hstepImpl).of_eq fun g => ?_
  induction g with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem computableSucc : ComputableRangeFindCondition := fun hc h =>
  (computableGtRange_7 hc h).comp Computable.succ |>.of_eq fun _ => rfl

end Arithmetic.V.SchemeSetting
