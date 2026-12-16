module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound

@[expose] public section

namespace Arithmetic.V.EffectiveForm

private theorem computableGtRange_2 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n => ∑ j ∈ Finset.range n, f j := by
  have h : Computable fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s + f j) n :=
    Computable.nat_rec Computable.id (Computable.const 0) <|
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.comp Computable.snd)) |>.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem computableBaseBound {B blockSizeImpl : ℕ → ℕ} (hB : Computable B) (hs : Computable blockSizeImpl) :
    Computable (baseBound B blockSizeImpl) := by
  have add : ∀ c, Computable fun k : ℕ => k + c := fun c =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const c)
  have term : Computable fun j => (B (blockSizeImpl j) + 1) * (blockSizeImpl j + 1) :=
    Primrec.nat_mul.to_comp.comp ((add 1).comp (hB.comp hs)) ((add 1).comp hs)
  have pow : Computable₂ fun a b : ℕ => a ^ b := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  exact Primrec.nat_add.to_comp.comp (pow.comp (add 2) (add 2))
    ((computableGtRange_2 term).comp (add 1))

private theorem computableJump_2 (hJImpl : ComputableJumpCondition) {G : ℕ → ℕ} (hG : Computable G) :
    ∀ n, Computable (jump^[n] G)
  | 0 => hG
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact hJImpl _ (computableJump_2 hJImpl hG n)

theorem blockSizeComputable : BlockSizeComputableCondition_3 := by
  intro hJImpl B blockSizeImpl hB hs hallImpl
  have he : Computable (vojtaBound B blockSizeImpl) :=
    computableJump_2 hJImpl (computableBaseBound hB hs) 7
  exact ⟨he, vojtaBound B blockSizeImpl, atSum (vojtaBound B blockSizeImpl), he, he.comp Primrec.nat_add.to_comp,
    hallImpl.2.1⟩

end Arithmetic.V.EffectiveForm
