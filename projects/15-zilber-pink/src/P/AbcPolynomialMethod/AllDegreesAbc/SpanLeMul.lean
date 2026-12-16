import P.AbcPolynomialMethod.AllDegreesAbc.SuccNormBound
import P.AbcPolynomialMethod.AllDegreesAbc.IsLtLeDef
import P.AbcPolynomialMethod.AllDegreesAbc.UnivFilter

namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem spanLeMul {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (ρ : ℝ)
    (hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → ArithmeticAllDegreesFormCondition_5 (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) :
    ∀ x ∈ span ℝ (Set.range b), ∃ u ∈ span ℤ (Set.range b), ‖x - u‖ ≤ d * √d * ρ / 2 := by
  intro x hx
  obtain ⟨b', hb', hSubmoduleEqLinearMap, hSubgroupBound⟩ := succNormBound E d b hb
  have hSpanIdentity_4 : span ℝ (Set.range b') = span ℝ (Set.range b) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), hSubmoduleEqLinearMap, Submodule.span_span_of_tower]
  have hLamBound_4 : ∀ y ∈ span ℝ (Set.range b'), y ≠ 0 → ArithmeticAllDegreesFormCondition_5 (span ℤ (Set.range b')) y → 1 ≤ ρ * ‖y‖ := by
    rw [hSpanIdentity_4, hSubmoduleEqLinearMap]
    exact hρ
  have hgs := isLtLeDef E d b' ρ hb' hSubgroupBound hLamBound_4
  obtain ⟨u, hu, hxu⟩ := univFilter_37 E d b' hb' x (by rw [hSpanIdentity_4]; exact hx)
  refine ⟨u, by rw [← hSubmoduleEqLinearMap]; exact hu, ?_⟩
  have hc : 0 ≤ (d : ℝ) * ρ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (norm_nonneg _).trans (hgs ⟨0, hd⟩)
  have hsum : ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ d * ((d : ℝ) * ρ) ^ 2 := by
    calc ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ ∑ _i : Fin d, ((d : ℝ) * ρ) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hgs i) 2
      _ = d * ((d : ℝ) * ρ) ^ 2 := by simp
  have hR : 0 ≤ (d : ℝ) * √d * ρ / 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hc]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero]
  have hsq : (√(d : ℝ)) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  calc ‖x - u‖ ^ 2 ≤ (∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2) / 4 := hxu
    _ ≤ d * ((d : ℝ) * ρ) ^ 2 / 4 := by gcongr
    _ = ((d : ℝ) * √d * ρ / 2) ^ 2 := by rw [div_pow, mul_pow, mul_pow, mul_pow, hsq]; ring

end Arithmetic.AllDegreesForm
