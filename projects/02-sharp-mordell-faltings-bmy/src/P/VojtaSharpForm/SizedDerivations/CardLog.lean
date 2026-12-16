module
public import P.VojtaSharpForm.SizedDerivations.GermSized

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.LiftCondition_10
open Matrix Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

private theorem mulIdentity_181 (w : Option Nat.Primes) (x y : ℚ) : elimPadicNorm w (x * y) = elimPadicNorm w x * elimPadicNorm w y := by
  cases w with
  | none => simp [elimPadicNorm, abs_mul]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [elimPadicNorm, padicNorm.mul]

private theorem oneIdentity_62 (w : Option Nat.Primes) : elimPadicNorm w 1 = 1 := by
  cases w with
  | none => simp [elimPadicNorm]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [elimPadicNorm]

private theorem powIdentity_524 (w : Option Nat.Primes) (x : ℚ) (n : ℕ) : elimPadicNorm w (x ^ n) = elimPadicNorm w x ^ n := by
  induction n with
  | zero => simp [oneIdentity_62]
  | succ n ih => rw [pow_succ, mulIdentity_181, ih, pow_succ]

private theorem valuePos_44 (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < elimPadicNorm w x := by
  cases w with
  | none => simpa [elimPadicNorm] using hx
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h := lt_of_le_of_ne (padicNorm.nonneg (p := (q : ℕ)) x) (fun h => hx (padicNorm.zero_of_padicNorm_eq_zero h.symm))
    simpa [elimPadicNorm] using h

theorem germInProof_3 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (hG : G' ≤ G) (h : ComputableFactorialCondition x V U G) : ComputableFactorialCondition x V U G' := by
  obtain ⟨o, ho, hs, hb⟩ := h
  exact ⟨o, ho, hG.trans hs, hb⟩

theorem cardLog_3 {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] (x : ι → ℚ)
    (x' : ι' → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (U' : Matrix β ι' ℚ) (G : ℝ) (c : Option Nat.Primes → ℚ)
    (hc : ∀ w, c w ≠ 0) (hfin : (Function.support fun w => c w - 1).Finite)
    (hlift : ∀ w (y : β → ℚ), CoeffCondition_6 w 1 x' (y ᵥ* U') → ∃ y' : κ → ℚ, CoeffCondition_6 w 1 x (y' ᵥ* V + (c w • y) ᵥ* U))
    (h : ComputableFactorialCondition x V U G) : ComputableFactorialCondition x' (matrixEmpty ι') U' (G + card β * ∑ᶠ w, Real.log (elimPadicNorm w (c w))) := by
  obtain ⟨o, ho, hs, hb⟩ := h
  set l : Option Nat.Primes → ℝ := fun w => Real.log (elimPadicNorm w (c w)) with hl
  have hSupportEqBy_15 : (Function.support l).Finite := by
    refine hfin.subset fun w hw => ?_
    intro h1
    apply hw
    simp only [hl]
    rw [sub_eq_zero.1 h1, oneIdentity_62, Real.log_one]
  have hSupportIdentity_13 : (Function.support fun w => (card β : ℝ) * l w).Finite :=
    hSupportEqBy_15.subset (Function.support_mul_subset_right _ _)
  refine ⟨fun w => o w + card β * l w, (ho.union hSupportIdentity_13).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho hSupportIdentity_13, ← mul_finsum]
    linarith
  · intro w C' C hC
    have mulLeAdd : ∀ a, CoeffCondition_6 w 1 x' (C a ᵥ* U') := by
      intro a
      have := hC a
      have e : (C' * matrixEmpty ι' + C * U') a = C a ᵥ* U' := by
        simp [matrixEmpty]
        rfl
      rwa [e] at this
    choose y' hy' using fun a => hlift w (C a) (mulLeAdd a)
    have key := hb w (Matrix.of y') (c w • C) (by
      intro a
      have e : (Matrix.of y' * V + (c w • C) * U) a = y' a ᵥ* V + (c w • C a) ᵥ* U := by
        rfl
      rw [e]
      exact hy' a)
    rw [Matrix.det_smul, mulIdentity_181, powIdentity_524] at key
    have hpos : 0 < elimPadicNorm w (c w) ^ card β := pow_pos (valuePos_44 w (hc w)) _
    have hexpImpl : elimPadicNorm w (c w) ^ card β = Real.exp (card β * l w) := by
      simp only [hl]
      rw [← Real.log_pow, Real.exp_log hpos]
    rw [hexpImpl] at key
    show elimPadicNorm w C.det ≤ Real.exp (-(o w + card β * l w))
    rw [show -(o w + card β * l w) = -o w - card β * l w by ring, Real.exp_sub]
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [mul_comm (Real.exp (card β * l w)) (elimPadicNorm w C.det)]

end Arithmetic.V.SharpForm.LiftCondition_10
