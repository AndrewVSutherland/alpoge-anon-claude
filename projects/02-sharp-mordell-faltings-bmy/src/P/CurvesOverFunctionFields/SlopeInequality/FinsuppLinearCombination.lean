import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem finsuppLinearCombination_2 : InterCondition_9 := by
  intro k F _ _ _ b m ξ c A hm h1 hc hA sp n
  have hOneIdentity_16 : ξ ≠ 0 := fun h => by simp [h] at h1
  have sh : ∀ (d : ℤ) (α : ℤ →₀ k), Finsupp.linearCombination k (fun j : ℤ => ξ ^ j)
      (α.equivMapDomain (Equiv.addRight d)) = ξ ^ d * α.sum fun j e => e • ξ ^ j := fun d α => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_equivMapDomain, Finsupp.mul_sum]
    exact Finsupp.sum_congr fun j _ => by rw [Equiv.coe_addRight, zpow_add₀ hOneIdentity_16, mul_smul_comm, mul_comm]
  induction n with
  | zero => exact fun a ha => ⟨0, by simp, by simpa using hA a ha⟩
  | succ n ih =>
    intro a ha
    obtain ⟨e, he, a', ha', a'', ha'', rfl⟩ := sp a ha
    obtain ⟨α, p1, p2⟩ := ih ha'
    obtain ⟨β, q1Impl, q2Impl⟩ := ih ha''
    refine ⟨Finsupp.single 0 e + c • α.equivMapDomain (Equiv.addRight 1) + c • β.equivMapDomain (Equiv.addRight (-1)),
      fun j => ?_, ?_⟩
    · have t : ∀ (x : k) (l : ℤ), b x ≤ b c ^ l.natAbs → j.natAbs ≤ l.natAbs + 1 → b (c * x) ≤ b c ^ j.natAbs :=
        fun x l h h' => by
          rw [map_mul]
          exact (mul_le_mul_right h _).trans ((pow_succ' _ _).ge.trans (pow_le_pow_of_le_one zero_le hc h'))
      refine b.map_add_le (b.map_add_le ?_ (t _ (j + -1) (p1 _) (by omega))) (t _ (j + - -1) (q1Impl _) (by omega))
      rw [Finsupp.single_apply]
      split_ifs with h
      · simpa [← h] using he
      · simp
    · rw [← Finsupp.linearCombination_apply k, map_add, map_add, map_smul, map_smul, sh, sh,
        Finsupp.linearCombination_single]
      have t : ∀ u y : F, m u = 1 → m y ≤ b c ^ n → m (c • u * y) ≤ b c ^ (n + 1) := fun u y h h' => by
        rw [Algebra.smul_def, map_mul, map_mul, hm, h, mul_one, pow_succ']
        exact mul_le_mul_right h' _
      convert m.map_add_le (t ξ _ h1 p2) (t ξ⁻¹ _ (by simp [h1]) q2Impl) using 2
      simp only [Algebra.smul_def c, Algebra.smul_def e, zpow_zero, zpow_one, zpow_neg]
      ring

end Arithmetic.FunctionFieldCurves.SlopeInequality
