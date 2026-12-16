module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

namespace Arithmetic.V.EffectiveForm

private theorem computableGtPow_3 {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun p : ℕ × ℕ => G^[p.1] p.2 := by
  have h : Computable fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) p.2 (fun _ y => G y) p.1 :=
    Computable.nat_rec Computable.fst Computable.snd
      (hG.comp (Computable.snd.comp Computable.snd)).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨n, b⟩ := p
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]

theorem computableConst : ComputableJumpCondition := fun G hG => by
  have hI := computableGtPow_3 hG
  have hPowEqLeTrans_5 : Computable fun b : ℕ => G^[99] b :=
    hI.comp ((Computable.const 99).pair Computable.id)
  exact (hI.comp (hPowEqLeTrans_5.pair Computable.id)).of_eq fun b => rfl

end Arithmetic.V.EffectiveForm
