module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.ComputableFactorialCondition

@[expose] public section

namespace Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl

def arithmeticSubmoduleMatrix_72 (N : ℕ) : ℕ := (N + 1) * N

theorem nBound_44 (N : ℕ) : N ≤ arithmeticSubmoduleMatrix_72 N := by
  unfold arithmeticSubmoduleMatrix_72
  nlinarith

theorem nLePow_17 (S N : ℕ) : N ≤ arithmeticSubmoduleMatrix_72^[S] N := by
  induction S generalizing N with
  | zero => simp
  | succ S ih =>
    rw [Function.iterate_succ_apply]
    exact (nBound_44 N).trans (ih _)

theorem maxEqPow_4 (S N : ℕ) : maxInProof_25 S N = arithmeticSubmoduleMatrix_72^[S] N := by
  induction S generalizing N with
  | zero => rfl
  | succ S ih =>
    rw [maxInProof_25, ih, Function.iterate_succ_apply]
    exact max_eq_right ((nBound_44 N).trans (nLePow_17 S _))

theorem powIdentity_336 (a n : ℕ) : (fun x => a * x)^[n] 1 = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem primrecInProof : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq fun p => powIdentity_336 p.1 p.2

def arithmeticSubmoduleMatrix_86 (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1, (p.1 + 1) * p.2)

theorem powEqFactorial_3 (n : ℕ) : arithmeticSubmoduleMatrix_86^[n] (0, 1) = (n, n.factorial) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, arithmeticSubmoduleMatrix_86, Nat.factorial_succ]

theorem primrecFactorial : Primrec Nat.factorial := by
  have hstepImpl : Primrec arithmeticSubmoduleMatrix_86 :=
    Primrec.pair (Primrec.succ.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  have h : Primrec fun n : ℕ => (arithmeticSubmoduleMatrix_86^[n] (0, 1)).2 :=
    Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.const (0, 1)) (hstepImpl.comp Primrec.snd).to₂)
  exact h.of_eq fun n => by rw [powEqFactorial_3]

theorem primrecToComp : ComputableFactorialCondition_2 := by
  refine ⟨?_, ?_, ?_⟩
  · have hstepImpl : Primrec arithmeticSubmoduleMatrix_72 := Primrec.nat_mul.comp Primrec.succ Primrec.id
    have h : Primrec fun p : ℕ × ℕ => arithmeticSubmoduleMatrix_72^[p.1] p.2 :=
      Primrec.nat_iterate Primrec.fst Primrec.snd (hstepImpl.comp Primrec.snd).to₂
    exact (h.of_eq fun p => (maxEqPow_4 p.1 p.2).symm).to₂.to_comp
  · have h : Primrec fun p : ℕ × ℕ => factorialInProof_17 p.1 p.2 :=
      Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (primrecInProof.comp (Primrec.const 2) Primrec.fst) (Primrec.succ.comp Primrec.fst))
        Primrec.snd
    exact h.to₂.to_comp
  · have hsum : Primrec fun a : ℕ × ℕ × ℕ => a.1 + a.2.1 :=
      Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    have h : Primrec fun a : ℕ × ℕ × ℕ => factorialInProof_113 a.1 a.2.1 a.2.2 :=
      Primrec.nat_mul.comp (primrecFactorial.comp hsum) (primrecInProof.comp (Primrec.snd.comp Primrec.snd) hsum)
    exact h.to_comp

end Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
