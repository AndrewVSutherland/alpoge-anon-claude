import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
namespace PureShimuraBounds.ContainsSpecialLinearCardCondition_7
def valuationLePow {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def PbImpl (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
variable {R j a c c' : ℕ} {f g : ℝ → ℝ}
theorem PbImpl.mono (h : PbImpl c f) (l : c ≤ c') : PbImpl c' f := fun x p => (h x p).trans (pow_le_pow_right₀ (by linarith) l)
variable (B : ContainsSpecialLinearImpl R)
include B
theorem toAddSubgroupAddMonoidHom : PbImpl (A j R) fun x => x := PbImpl.mono (c := 1) (fun x p => by rw [abs_of_nonneg p]; linarith) (ValInvImpTheory.coeffEqSupport B (by decide))
theorem existsIsUnitFactorial_2 (h : a ≤ A j R) : PbImpl (A j R) fun _ => a := PbImpl.mono (fun x p => (Nat.abs_cast a).trans_le
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))) h
theorem valuationEqOne_3 : PbImpl (A j R) fun _ => 1 := by simpa using existsIsUnitFactorial_2 B (a := 1) (ValInvImpTheory.coeffEqSupport B (by decide))
theorem subInProof_7 : PbImpl (A j R) fun _ => 2 := existsIsUnitFactorial_2 B (a := 2) (ValInvImpTheory.coeffEqSupport B (by decide))
theorem primrecEqAdd (p : PbImpl (A j R) f) (q : PbImpl (A j R) g) : PbImpl (A (j + 1) R) fun x => f x + g x := PbImpl.mono (c := A j R + 1) (fun x h =>
  (abs_add_le _ _).trans (by rw [pow_succ]; nlinarith [p x h, q x h, mul_nonneg h ((abs_nonneg _).trans (p x h))]))
  (ValInvImpTheory.ad B le_rfl (ValInvImpTheory.coeffEqSupport B (by decide)))
theorem pm (p : PbImpl (A j R) f) (q : PbImpl (A j R) g) : PbImpl (A (j + 1) R) fun x => f x * g x := PbImpl.mono (fun x h => by
  rw [abs_mul, pow_add]; exact mul_le_mul (p x h) (q x h) (abs_nonneg _) ((abs_nonneg _).trans (p x h))) (ValInvImpTheory.ad B le_rfl le_rfl)
theorem finrankEqSubmodule (p : PbImpl (A j R) f) (h : a ≤ A j R) : PbImpl (A (j + 1) R) fun x => f x ^ a := PbImpl.mono (fun x q => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (p x q) a) (ValInvImpTheory.evalGtIdentity B le_rfl h)
end PureShimuraBounds.ContainsSpecialLinearCardCondition_7
