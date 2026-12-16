import P.AbcPolynomialMethod.AtomRules.ComputableArithmeticCondition

namespace Arithmetic.E.AtomRulesTheory
open ArithmeticProofFramework

theorem primeCondition : PrimeCondition_15 := by
  intro q J hq hJImpl hle
  by_contra hNeInProof
  have h0 : J = 0 := le_antisymm (not_lt.mp hNeInProof) hJImpl
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith

theorem sumCondition : SumCondition := by
  intro α pl c k b hlen hb hc
  induction pl generalizing k with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨le_refl 0, mul_nonneg (Nat.cast_nonneg _) hb⟩
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hlen' : t.length ≤ k' := by simp at hlen; omega
      have ih' := ih k' hlen' (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      have ha := hc a (by simp)
      simp only [List.map_cons, List.sum_cons]
      push_cast
      constructor <;> nlinarith [ih'.1, ih'.2, ha.1, ha.2]

end Arithmetic.E.AtomRulesTheory
