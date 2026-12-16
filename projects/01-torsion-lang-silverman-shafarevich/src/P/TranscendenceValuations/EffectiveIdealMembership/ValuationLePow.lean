import Mathlib

set_option autoImplicit false
namespace UniformPoints.IrreducibleOrFactorSubsetSdiffTheory
def primrecGtUnpair_2 (c : ℕ → ℕ) (δ : ℕ) : ℕ := c (δ + (c (δ + 1) + 1) * 2 + 1) + (δ + (c (δ + 1) + 1) * 2)
def valuationLePow (T n : ℕ) : ℕ := 2 ^ ((T + 1) * n) * (T + 1)
theorem specialisesElim {a e T : ℕ} (h : a ≤ T) (h' : e ≤ T) (n : ℕ) : 2 ^ a * (valuationLePow T n + e + 1) ≤ valuationLePow T (n + 1) := by
  have l : T + 1 ≤ valuationLePow T n := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have : valuationLePow T (n + 1) = 2 ^ T * (valuationLePow T n + valuationLePow T n) := by unfold valuationLePow; ring
  rw [this]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h) (by omega)
theorem degreeOfLeN (c : ℕ → ℕ) (n δ : ℕ) : δ ≤ (primrecGtUnpair_2 c)^[n] δ := Function.id_le_iterate_of_id_le (f := primrecGtUnpair_2 c) (fun x => show x ≤ primrecGtUnpair_2 c x by unfold primrecGtUnpair_2; omega) n δ
theorem computableGtPow_7 {c : ℕ → ℕ} (h : Computable c) : Computable fun σ => valuationLePow ((primrecGtUnpair_2 c)^[2 ^ σ + 1] (7 * σ + 2)) (2 ^ σ + 1) := by
  have ad := Primrec.nat_add.to_comp
  have mu := Primrec.nat_mul.to_comp
  have finrankEqSubmodule := (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have injectiveIdentity := Computable.succ
  have m : Computable fun δ => δ + (c (δ + 1) + 1) * 2 := ad.comp .id (mu.comp (injectiveIdentity.comp (h.comp injectiveIdentity)) (.const 2))
  have p : Computable (primrecGtUnpair_2 c) := ad.comp (h.comp (injectiveIdentity.comp m)) m
  have n : Computable fun σ : ℕ => 2 ^ σ + 1 := injectiveIdentity.comp (finrankEqSubmodule.comp (.const 2) .id)
  have e : ∀ k x, Nat.rec (motive := fun _ => ℕ) x (fun _ y => primrecGtUnpair_2 c y) k = (primrecGtUnpair_2 c)^[k] x := fun k x => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  have t : Computable fun σ => (primrecGtUnpair_2 c)^[2 ^ σ + 1] (7 * σ + 2) + 1 := injectiveIdentity.comp ((Computable.nat_rec n (ad.comp (mu.comp (.const 7) .id) (.const 2)) (h := fun _ q => primrecGtUnpair_2 c q.2)
    (p.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => e (2 ^ σ + 1) (7 * σ + 2))
  exact mu.comp (finrankEqSubmodule.comp (.const 2) (mu.comp t n)) t
end UniformPoints.IrreducibleOrFactorSubsetSdiffTheory
