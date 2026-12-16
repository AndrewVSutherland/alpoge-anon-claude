module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Specialise
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Corollaries.GeneratedCotangent

theorem computableArithmetic_2 (hJImpl : Arithmetic.V.EffectiveForm.ComputableJumpCondition) {G : ℕ → ℕ} (hG : Computable G)
    (i : ℕ) : Computable (Arithmetic.V.EffectiveForm.jump^[i] G) := by
  induction i with
  | zero => exact hG
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact hJImpl _ ih

theorem computableArithmetic_3 {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (Arithmetic.V.EffectiveForm.atSum G) :=
  hG.comp Primrec.nat_add.to_comp

end Corollaries.GeneratedCotangent
