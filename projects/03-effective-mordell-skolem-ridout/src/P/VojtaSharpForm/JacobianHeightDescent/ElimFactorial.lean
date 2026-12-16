module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticDepthCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

namespace SubmoduleConditionCondition_37

def elimFactorial (n : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (n.factorial : ℝ) fun _ => 1

theorem elimFactorialPos (n : ℕ) (w : Option Nat.Primes) : 0 < elimFactorial n w := by
  cases w <;> simp [elimFactorial, Nat.factorial_pos]

theorem logEqZero_15 (n : ℕ) (q : Nat.Primes) : Real.log (elimFactorial n (some q)) = 0 := by
  simp [elimFactorial]

theorem detLeCard_20 {β : Type} [Fintype β] [DecidableEq β] {A : AbsoluteValue ℚ ℝ}
    (hA : IsNonarchimedean A) {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, A (M i j) ≤ X) :
    A M.det ≤ X ^ card β := by
  rw [Matrix.det_apply]
  obtain ⟨σ, -, hσ⟩ := hA.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm β => Equiv.Perm.sign σ • ∏ i, M (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  rw [A.map_units_int_smul, A.map_prod]
  calc ∏ i, A (M (σ i) i) ≤ ∏ _i : β, X := by
        gcongr with i
        exact hX _ _
    _ = X ^ card β := by simp

theorem detLeElimFactorial (hP : PlaceDeterminants.NumberFieldPlaceCondition) {β : Type} [Fintype β] [DecidableEq β] (w : Option Nat.Primes)
    {M : Matrix β β ℚ} {X : ℝ} (hX : ∀ i j, elimPadicNorm w (M i j) ≤ X) :
    elimPadicNorm w M.det ≤ elimFactorial (card β) w * X ^ card β := by
  have hX' : ∀ i j, PlaceDeterminants.surjectiveIffValuation w (M i j) ≤ X := fun i j => by rw [hP.1]; exact hX i j
  rw [← hP.1]
  cases w with
  | none => simpa [elimFactorial, nsmul_eq_mul] using Matrix.det_le hX'
  | some q => simpa [elimFactorial] using detLeCard_20 (hP.2.1 q) hX'

theorem addIdentity_713 {ι κ β : Type} [Fintype κ] [Fintype β] (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ)
    (C' : Matrix β κ ℚ) (C : Matrix β β ℚ) (a : β) : (C' * V + C * U) a = C' a ᵥ* V + C a ᵥ* U := by
  ext l; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem mulIdentity_897 {β : Type} [Fintype β] (C B : Matrix β β ℚ) (a a' : β) :
    (C * B * Cᵀ) a a' = C a ⬝ᵥ B *ᵥ C a' := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem detLeElimFactorial_2 (hP : PlaceDeterminants.NumberFieldPlaceCondition) {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {B : Matrix β β ℚ} {w : Option Nat.Primes} {s : ℝ}
    (hs : ∀ c c' y y', CoeffCondition_6 w 1 x (c ᵥ* V + y ᵥ* U) → CoeffCondition_6 w 1 x (c' ᵥ* V + y' ᵥ* U) →
      elimPadicNorm w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp s)
    {C' : Matrix β κ ℚ} {C : Matrix β β ℚ} (hC : ∀ a, CoeffCondition_6 w 1 x ((C' * V + C * U) a)) :
    elimPadicNorm w C.det ^ 2 * elimPadicNorm w B.det ≤ elimFactorial (card β) w * Real.exp (card β * s) := by
  have hM : ∀ a a', elimPadicNorm w ((C * B * Cᵀ) a a') ≤ Real.exp s := fun a a' => by
    rw [mulIdentity_897]
    exact hs _ _ _ _ (addIdentity_713 V U C' C a ▸ hC a) (addIdentity_713 V U C' C a' ▸ hC a')
  have h := detLeElimFactorial hP w hM
  rw [det_mul, det_mul, det_transpose, ← Real.exp_nat_mul] at h
  simpa [← hP.1, map_mul, sq, mul_comm, mul_left_comm, mul_assoc] using h

end SubmoduleConditionCondition_37

open SubmoduleConditionCondition_37 in
theorem hboundCard : SubmoduleConditionCondition_37 := by
  intro hP ι κ β _ _ _ x V U B b hB hb hbound
  set n := card β
  obtain ⟨hL, hL0Impl, -⟩ := hP.2.2 _ hB
  set L : Option Nat.Primes → ℝ := fun w => Real.log (elimPadicNorm w B.det)
  set K : Option Nat.Primes → ℝ := fun w => Real.log (elimFactorial n w)
  have hK : (Function.support K).Finite := (Set.finite_singleton none).subset fun w hw => by
    cases w with
    | none => rfl
    | some q => exact absurd (logEqZero_15 n q) hw
  have hRangeIdentity_19 : ∑ᶠ w, K w = Real.log n.factorial := by
    rw [finsum_eq_single K none fun w hw => by
      cases w with
      | none => exact absurd rfl hw
      | some q => exact logEqZero_15 n q]
    simp [K, elimFactorial]
  have hfactImpl : Real.log n.factorial ≤ 2 * n ^ 2 := by
    calc Real.log n.factorial ≤ Real.log ((n : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast n.factorial_pos) (by exact_mod_cast n.factorial_le_pow)
      _ = n * Real.log n := Real.log_pow _ _
      _ ≤ n * n := mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) n.cast_nonneg
      _ ≤ 2 * n ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
  refine ⟨fun w => -1 / 2 * (n * b w - L w + K w), ?_, ?_, ?_⟩
  · refine ((hb.union hL).union hK).subset fun w hw => ?_
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hw (by simp [L, h.1.1, h.1.2, h.2])
  · have hnb : (Function.support fun w => (n : ℝ) * b w).Finite :=
      hb.subset fun w hw => by
        simp only [Function.mem_support] at hw ⊢
        exact right_ne_zero_of_mul hw
    have hSupportIdentity_27 : (Function.support fun w => (n : ℝ) * b w - L w).Finite :=
      (hnb.union hL).subset (Function.support_sub _ _)
    rw [← mul_finsum, finsum_add_distrib hSupportIdentity_27 hK, finsum_sub_distrib hnb hL, ← mul_finsum, hL0Impl, hRangeIdentity_19]
    nlinarith
  · intro w C' C hC
    show elimPadicNorm w C.det ≤ Real.exp (-(-1 / 2 * (n * b w - Real.log (elimPadicNorm w B.det) + Real.log (elimFactorial n w))))
    by_cases hC0Impl : C.det = 0
    · rw [hC0Impl, ← hP.1, map_zero]
      exact (Real.exp_pos _).le
    have hD : 0 < elimPadicNorm w C.det := by rw [← hP.1]; exact (PlaceDeterminants.surjectiveIffValuation w).pos hC0Impl
    have hE : 0 < elimPadicNorm w B.det := by rw [← hP.1]; exact (PlaceDeterminants.surjectiveIffValuation w).pos hB
    have hk := elimFactorialPos n w
    have differentiableOnEqExp := Real.log_le_log (by positivity) (detLeElimFactorial_2 hP (hbound w) hC)
    rw [Real.log_mul (by positivity) hE.ne', Real.log_pow, Real.log_mul hk.ne' (Real.exp_pos _).ne',
      Real.log_exp] at differentiableOnEqExp
    have hn : ((card β : ℕ) : ℝ) = n := rfl
    rw [hn] at differentiableOnEqExp
    calc elimPadicNorm w C.det = Real.exp (Real.log (elimPadicNorm w C.det)) := (Real.exp_log hD).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast at differentiableOnEqExp ⊢; linarith)

end Arithmetic.V.SharpForm
