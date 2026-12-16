module
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition

@[expose] public section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_33
open Variety Arithmetic.V.SchemeSetting

variable {F : Type} [Field F] [NumberField F]

theorem normEqOne (hL : NumberFieldPlaceCondition) (w : Place F) : w.norm 1 = 1 := by
  obtain ⟨hmul, -, -, hzeroImpl, -⟩ := (hL F).1 w 1 1
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (hzeroImpl.1 h)
  rw [mul_one] at hmul
  exact mul_left_cancel₀ h0 (hmul.symm.trans (mul_one _).symm)

theorem boundIdentity (hL : NumberFieldPlaceCondition) (w : Place F) (N : ℕ+) (e : ℕ) : w.bound (N ^ e) = w.bound N ^ e := by
  induction e with
  | zero => simp [Place.bound, normEqOne hL w]
  | succ e ih => rw [pow_succ, pow_succ, ((hL F).2.1 w (N ^ e) N).2.1, ih]

theorem boundBound_3 (hL : NumberFieldPlaceCondition) (w : Place F) {ι : Type} [Fintype ι] (N : ι → ℕ+) (i : ι) :
    w.bound (N i) ≤ w.bound (∏ j, N j) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i), ((hL F).2.1 w _ _).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w (N i) 1).1) ((hL F).2.1 w _ 1).1

private theorem finsuppLeM (hL : NumberFieldPlaceCondition) (w : Place F) : ∀ {n : ℕ} (x : Fin n → F) (c : ℝ), 0 ≤ c →
    (∀ a, w.norm (x a) ≤ c) → w.norm (∑ a, x a) ≤ w.bound 2 ^ n * c := by
  intro n
  induction n with
  | zero =>
    intro x c hc _
    have h0 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
    simpa [h0] using hc
  | succ n ih =>
    intro x c hc hx
    have h2 : 1 ≤ w.bound 2 := ((hL F).2.1 w 2 1).1
    have hpowImpl : 1 ≤ w.bound 2 ^ n := one_le_pow₀ h2
    rw [Fin.sum_univ_succ]
    refine (((hL F).1 w (x 0) (∑ a : Fin n, x a.succ)).2.2.2.2).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (ih _ c hc fun a => hx a.succ)) (zero_le_one.trans h2)
    exact (hx 0).trans (le_mul_of_one_le_left hc hpowImpl)

theorem oneLeBound_4 (hL : NumberFieldPlaceCondition) (w : Place F) {n : ℕ} (x : Fin n → F)
    (hx : ∑ a, x a = 1) : ∃ a, 1 ≤ w.bound (2 ^ n) * w.norm (x a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hx
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => w.norm (x a)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨a, ?_⟩
  have h := finsuppLeM hL w x (w.norm (x a)) ((hL F).1 w (x a) 0).2.2.1 fun b => ha b (Finset.mem_univ b)
  rwa [hx, normEqOne hL w, ← boundIdentity hL w 2 n] at h

omit [NumberField F]
variable {k : Type} [Field k] {V : Variety k} [Algebra k F]

theorem valueIdentity_5 (P : V.Point F) {f : V.K} (hf : RegAt P.pt f) (e : ℕ) :
    P.value (f ^ e) = P.value f ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), P.schemeIdentity, map_one]
  | succ e ih => rw [pow_succ, pow_succ, P.mulDistinct ((localRingImpl P.pt).pow_mem hf e) hf, ih]

theorem valueIdentity_4 (P : V.Point F) {n : ℕ} (f : Fin n → V.K) (hf : ∀ a, RegAt P.pt (f a)) :
    P.value (∑ a, f a) = ∑ a, P.value (f a) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [← map_zero (algebraMap k V.K), P.schemeIdentity, map_zero]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, P.valueIdentity_2 (hf 0) ((localRingImpl P.pt).sum_mem fun a _ => hf a.succ),
      ih _ fun a => hf a.succ]

end Arithmetic.CompleteVarieties.ArithmeticCondition_33
