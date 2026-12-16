import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.SNeFractionalIdeal
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.ExpLeDet
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.VEqZero
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.IntermediateFieldLeFactorial
import P.EffectiveAbelianVarieties.RiemannForms.ComputablePredComputable

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex

theorem cardLtFactorial (g : ℕ) : 4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (factorialInProof g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (factorialInProof g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [factorialInProof, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have g0Impl : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem factorialMatrix (g : ℕ) : MatrixReduceRelationPhaseData (factorialInProof g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | MatrixIsSymmHermiteHermiteData Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = hermiteInProof Ω := by simp [trace, hermiteInProof]
  refine ⟨fun Ω h => h.pNeEval, fun Ω h => sNeFractionalIdeal h, fun Ω h x => ?_, fun r =>
    ⟨_, isCompactBound g r, fun Ω h => h.1.pNeEval, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.normBoundInProof_2 le_rfl, ⟨1 / (2 * (factorialInProof g : ℝ) ^ g), _, _, _, ?_,
      cardLtFactorial g, fun Ω h => ⟨fun a => ?_, nNeValuation 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.intermediateFieldLeFactorial ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z hZImpl k => h.vEqZero_2 le_rfl hZImpl k⟩
  · have := h.aevalEqZero_3 x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [hermiteInProof_2, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold factorialInProof
    positivity
  · refine (h.expLeDet le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold factorialInProof; positivity)]

theorem mvPolynomialValuation : NumberFieldFinrankCondition :=
  ⟨factorialInProof, fun g => 4 * (g + 1).factorial, by unfold factorialInProof; fun_prop, by fun_prop, fun g =>
    ⟨by unfold factorialInProof; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _, by positivity,
      _, factorialMatrix g⟩⟩

end ExplicitAbelianVarieties
