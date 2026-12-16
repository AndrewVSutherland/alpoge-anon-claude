import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.TermPosDef

namespace ExplicitAbelianVarieties.ThetaHeights.IndexLatticeConditionCondition

open ThetaCharacteristics.K

variable {g M N c : ℕ}

def mulLtMulOfPosLeft (c₀ : 0 < c) (h : c * M = N) (b : toLexInProof (Fin g) M) : toLexInProof (Fin g) N :=
  (fun i => ⟨c * b.1 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.1 i).2 c₀⟩,
    fun i => ⟨c * b.2 i, h ▸ Nat.mul_lt_mul_of_pos_left (b.2 i).2 c₀⟩)

theorem neCastMulEq (c₀ : 0 < c) (h : c * M = N) (b : toLexInProof (Fin g) M) : mvPolynomialEqAeval (mulLtMulOfPosLeft c₀ h b) = mvPolynomialEqAeval b := by
  subst h
  have c₁ : (c : ℝ) ≠ 0 := by exact_mod_cast c₀.ne'
  ext i <;> simp only [mvPolynomialEqAeval, mulLtMulOfPosLeft, Nat.cast_mul] <;> rw [mul_div_mul_left _ _ c₁]

theorem smulSmulValuationIdentityEq (c₀ : 0 < c) (h : c * M = N) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : toLexInProof (Fin g) M)
    (x : V (Fin g)) : valuationIdentity_18 M Ω b ((c : ℝ) • x) = valuationIdentity_18 N Ω (mulLtMulOfPosLeft c₀ h b) x := by
  have e : (M : ℝ) • (c : ℝ) • x = (N : ℝ) • x := by rw [smul_smul, ← h]; push_cast; ring_nf
  simp only [valuationIdentity_18, valuationIdentity_4, fieldIdentity, Matrix.of_apply, neCastMulEq, e]

theorem intermediateFieldEqValuation (c₀ : 0 < c) (h : c * 8 = N) {Ω : Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : Ω.IsSymm)
    (b : toLexInProof (Fin g) 8) : intermediateFieldInProof_3 8 Ω b = valuationIdentity_4 N Ω 0 (mulLtMulOfPosLeft c₀ h b) := by
  simp [intermediateFieldInProof_3, valuationIdentity_4, fieldIdentity, neCastMulEq, sym, intermediateFieldIdentity_3 mvPowerSeriesPderiv, SpanBoundArithmeticActionCondition.oneIdentity]

end ExplicitAbelianVarieties.ThetaHeights.IndexLatticeConditionCondition
