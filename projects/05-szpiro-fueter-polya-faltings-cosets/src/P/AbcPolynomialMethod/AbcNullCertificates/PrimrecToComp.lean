module
public import P.AbcPolynomialMethod.AbcNullCertificates.ComputableFactorialCondition

@[expose] public section

namespace Arithmetic.BinaryForms.MonicCondition

namespace ComputableFactorialCondition_2

theorem powIdentity_301 (n : ℕ) : 4 ^ n = (fun x : ℕ => 4 * x)^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, pow_succ, mul_comm]

theorem primrecInProof_13 (q : ℕ) : Primrec (sizeDepthFactorial q) := by
  have hexpImpl : Primrec fun l : ℕ => (l + arithmeticMonicCondition_2 q + 1) / 2 :=
    Primrec.nat_div.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp .id (.const _)) (.const _)) (.const _)
  have hmul : Primrec₂ fun (_ : ℕ) (x : ℕ) => 4 * x :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 4) Primrec₂.right
  refine (Primrec.nat_sub.comp (Primrec.nat_iterate hexpImpl (.const 1) hmul) (.const 1)).of_eq
    fun l => ?_
  simp only [sizeDepthFactorial, powIdentity_301]

theorem primrecGtPow_5 (q : ℕ) :
    Primrec fun l => 2 * (8 * (sizeDepthFactorial q l + 1) ^ 2 * (l + (arithmeticMonicCondition_3 q + 2))) := by
  have hsucc : Primrec fun l => sizeDepthFactorial q l + 1 :=
    Primrec.nat_add.comp (primrecInProof_13 q) (.const 1)
  refine (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (.const 8) (Primrec.nat_mul.comp hsucc hsucc))
    (Primrec.nat_add.comp .id (.const (arithmeticMonicCondition_3 q + 2))))).of_eq fun l => ?_
  simp only [sq, id]

theorem primrecFactorial_5 (q : ℕ) : Primrec (factorialInProof_7 q) := by
  have existsSmall : Primrec fun l => 2 * sizeDepthFactorial q l :=
    Primrec.nat_mul.comp (.const 2) (primrecInProof_13 q)
  have hstepImpl : Primrec₂ fun (_ : ℕ) (N : ℕ) => (N + 1) * N :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.right (Primrec₂.const 1)) Primrec₂.right
  exact (Primrec.nat_iterate existsSmall (primrecGtPow_5 q) hstepImpl).of_eq fun l => rfl

end ComputableFactorialCondition_2

open ComputableFactorialCondition_2 in
theorem primrecToComp : ComputableFactorialCondition_2 :=
  fun q => ⟨(primrecInProof_13 q).to_comp, (primrecFactorial_5 q).to_comp⟩

end Arithmetic.BinaryForms.MonicCondition
