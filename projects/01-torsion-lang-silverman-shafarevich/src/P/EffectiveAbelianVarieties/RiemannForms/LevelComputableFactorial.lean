import P.EffectiveAbelianVarieties.RiemannForms.ComputableConditionCondition
import P.EffectiveAbelianVarieties.RiemannForms.SubringMatrixAddSubgroupConditionMono
import P.EffectiveAbelianVarieties.RiemannForms.CancelBlockDiagonal
import P.EffectiveAbelianVarieties.RiemannForms.ComputableFactorial2
import P.EffectiveAbelianVarieties.RiemannForms.Factorial2
import P.EffectiveAbelianVarieties.RiemannForms.ComputableSum
import P.EffectiveAbelianVarieties.RiemannForms.EvalIdentityFixCut
import P.EffectiveAbelianVarieties.RiemannForms.ExistsIsIntegralFunctionField
import P.EffectiveAbelianVarieties.RiemannForms.MulEqFactorial2
import P.EffectiveAbelianVarieties.RiemannForms.DegGood

namespace ExplicitAbelianVarieties

open Matrix

theorem funPropGood_5 (p : ComputableFactorialCondition_5) (q : ComputableNumberFieldCondition_9) : ComputableCondition_105 := by
  obtain ⟨P, hP, p⟩ := p
  obtain ⟨H, R, hH, hR, q⟩ := q
  refine ⟨fun n => H (n + P n) + P n, fun n => R (n + P n), by fun_prop, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, N, s, d, a, b⟩ := p n K A σ U t u hK hA good x
  replace b (k) (z) (hz : z ∈ addSubgroupInProof_3 Ω) : (k + P n).factorial • N *ᵥ z ∈ u.ker := by
    obtain ⟨c, e⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (P n) k)
    rw [e, mul_nsmul]
    exact nsmul_mem (b z hz) c
  obtain ⟨⟨L, _, i, y, κ, e, deg, ht⟩, polynomialMvPolynomial_10⟩ := q (n + P n) K A σ U t u Ω N
    ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩ (hA.trans le_self_add)
    (fun w E c => good w E (le_self_add.trans_lt c)) x s d (fun z o => (a z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (b n _ ⟨m, rfl⟩)
  exact ⟨Ω, N, s, d, a, b _, ⟨L, ‹_›, i, y, κ, e, deg.trans le_self_add, ht.trans (Nat.cast_le.2 le_self_add)⟩, polynomialMvPolynomial_10⟩

theorem levelComputableFactorial : ComputableConditionCondition_17 := fun h =>
  have ⟨_, _, hM, hC, h, level⟩ := computableDivisibility h
  have p := funPropGood_2 (computableFunProp_3 (computableFactorial_28 computableFactorial_26) hM hC h level)
    existsIsIntegralFunctionField mulEqFactorial
  ⟨funPropGood_5 p (replaceComputable computableCondition_3 hM hC h),
    addSubgroupCard p (computableSum_3 computableCondition_3 hM hC h level)⟩

end ExplicitAbelianVarieties
