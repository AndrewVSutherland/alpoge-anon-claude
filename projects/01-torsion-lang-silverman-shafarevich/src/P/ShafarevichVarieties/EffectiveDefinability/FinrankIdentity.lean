import Mathlib

set_option autoImplicit false
namespace EffectiveDefinability.PrimrecEncTheory

def finrankIdentity_2 (b : ℕ → ℕ) (k j : ℕ) : ℕ := if j % 2 = 0 then j else if j / 2 = 0 then 2 * k.unpair.2 + 1 else 2 * b k.unpair.1 + 1
theorem primrecGtAdd_2 {α : Type} [Primcodable α] {g : α → ℕ} (h : Primrec g) : Primrec fun a => 2 * g a + 1 := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) h)
theorem primrecGtUnpair_5 : Primrec fun k : ℕ => k.unpair.1 := Primrec.fst.comp Primrec.unpair
theorem primrecGtUnpair_4 : Primrec fun k : ℕ => k.unpair.2 := Primrec.snd.comp Primrec.unpair
theorem primrecFinrankIdentity {b : ℕ → ℕ} (hb : Primrec b) : Primrec₂ (finrankIdentity_2 b) :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)) Primrec.snd
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)) (primrecGtAdd_2 (primrecGtUnpair_4.comp Primrec.fst))
      (primrecGtAdd_2 (hb.comp (primrecGtUnpair_5.comp Primrec.fst))))
theorem primrecGtUnpair_6 : Primrec₂ fun k _ : ℕ => 2 * k.unpair.2 + 1 := primrecGtAdd_2 (primrecGtUnpair_4.comp Primrec.fst)
theorem extendIff {T : Type} {c : T → ℕ} (h : Function.Injective c) (u : ℕ → ℂ) (z : ∀ n, (¬ ∃ i, c i = n) → u n = 0) : Function.extend c (u ∘ c) 0 = u := by
  funext n
  by_cases e : ∃ i, c i = n
  · obtain ⟨i, rfl⟩ := e
    exact h.extend_apply _ _ i
  · rw [Function.extend_apply' _ _ _ e, z n e]
    rfl
end EffectiveDefinability.PrimrecEncTheory
