module
public import P.DiophantineApplications.RationalDistanceSets.LiftCondition3
public import P.DiophantineApplications.RationalDistanceSets.MulHeightEqExp
public import P.DiophantineApplications.ConsecutiveSquareValues.HboundIsIntegral

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open NumberField Module Height AbcStatement

private theorem intermediateFieldEqTop_42 {K : Type} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {y : K} (hy : ∀ q : ℚ, y ≠ q) :
    IntermediateField.adjoin ℚ ({y} : Set K) = ⊤ := by
  have : IsSimpleOrder (IntermediateField ℚ K) :=
    IntermediateField.isSimpleOrder_of_finrank_prime ℚ K (hK ▸ Nat.prime_two)
  refine (eq_bot_or_eq_top (IntermediateField.adjoin ℚ ({y} : Set K))).resolve_left fun h => ?_
  have hmem : y ∈ (⊥ : IntermediateField ℚ K) := h ▸ IntermediateField.mem_adjoin_simple_self ℚ y
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  exact hy q (by simpa using hq.symm)

theorem mulHeightOneLeMulHeight : CorollariesCondition_415 := by
  intro hS K _ _ x hK hx
  obtain ⟨logMax_18, D, hD, hint, realInProof_52⟩ := hS K x
  set H := mulHeight₁ x with hPInProof_3
  have hH : 1 ≤ H := one_le_mulHeight₁ x
  have hy : ∀ q : ℚ, (D : K) * x ≠ q := by
    intro q hq
    refine hx (q / D) ?_
    rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff (by exact_mod_cast hD.ne'), mul_comm, hq]
  have hbound : ∀ φ : K →+* ℂ, ‖φ ((D : K) * x)‖ ≤ H ^ 2 := by
    intro φ
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, sq]
    exact mul_le_mul realInProof_52 ((norm_embedding_le_house x φ).trans logMax_18) (norm_nonneg _)
      (by linarith)
  have hdisc := hboundIsIntegral K _ (H ^ 2) (one_le_pow₀ hH) hint
    (intermediateFieldEqTop_42 hK hy) hbound
  have logInProof_157 : Real.log H = 2 * ht x := by
    rw [hPInProof_3, mulHeightEqExp, hK, Real.log_exp]
    norm_num
  have hLogIdentity_183 : Real.log (2 * H ^ 2) = Real.log 2 + 2 * Real.log H := by
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    norm_num
  rw [hK, hLogIdentity_183, logInProof_157, show ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1) = 2 by norm_num] at hdisc
  linarith [Real.log_two_lt_d9]

end Corollaries.RationalDistanceSets
