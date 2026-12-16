module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

namespace Arithmetic.V.EffectiveForm

private theorem computableGtPow_3 {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b => G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b => by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem computableConst : ComputableJumpCondition := fun _ hG =>
  computableGtPow_3 hG (computableGtPow_3 hG (Computable.const 99) Computable.id) Computable.id

end Arithmetic.V.EffectiveForm
