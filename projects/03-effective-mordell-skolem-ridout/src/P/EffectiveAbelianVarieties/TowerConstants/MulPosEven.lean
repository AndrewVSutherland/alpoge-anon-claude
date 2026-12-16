import P.EffectiveAbelianVarieties.TowerConstants.Natural
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.HasDerivAtGtInr
import P.EffectiveAbelianVarieties.ComputableUniformBounds.LeftNeZeroOfMulRightNeZeroOfMul
import P.EffectiveAbelianVarieties.ComputableUniformBounds.MatrixPeriodPeriodData

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Arithmetic.AbelianHeights Arithmetic.AbelianHeights.ThetaEmbeddingBounds MvPolynomial

private theorem valuationIdentityIdentity_104 {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) (a : V (Fin g)) :
    expInProof_9 N Ω (mapsToIdentity Ω a) = ex (-(ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)) • fun b => phaseInProof_2 b * valuationIdentity_4 N Ω a b := by
  funext b
  have e := congrFun (inrIdentity_4 (P := (Ω, mapsToIdentity Ω a)) h b) (.inl (.inl true))
  simp only [inlIsRight, elimInProof_22, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, inlInrTerm,
    inlInr_13, one_mul] at e
  rw [expInProof_9, e, Pi.smul_apply, smul_eq_mul, valuationIdentityEqIntermediate h, intermediateFieldEqTerm h.1, ← mul_assoc, mul_mul_mul_comm,
    ← addEqMul_2, neg_add_cancel, oneIdentity_14, one_mul]

theorem mulPosEven : MatrixMvPolynomialCondition_8 naturalInProof_15 := by
  intro g N k hN h₂ hk
  refine ⟨Nat.mul_pos hN hk, fun τ G h hG hz z => ?_⟩
  have even := even_iff_two_dvd.2 h₂
  obtain ⟨P, hP⟩ := subringMvPolynomial.algebraMapEqAeval h
  obtain ⟨a, rfl⟩ := P.surjective z
  have link (a) : eval (expInProof_9 N τ (mapsToIdentity τ a)) G = 0 ↔
      eval (fun b => phaseInProof_2 b * valuationIdentity_4 N τ a b) G = 0 := by
    rw [valuationIdentityIdentity_104 h, mvPolynomialIdentity_5 hG, mul_eq_zero_iff_left (pow_ne_zero _ (valueNeZero_7 _))]
  rw [hP, link]
  by_contra ne
  obtain ⟨l, hl⟩ := (WittVectorMvPolynomialCondition.eval (x := fun a b => phaseInProof_2 b * valuationIdentity_4 N τ a b) (w := 1)
    (fun b => (WittVectorMvPolynomialCondition.const _).mul (valuationIdentityGt h even b)) hG).evalNeZero_3 h even (Nat.mul_pos hN hk).ne'
    dvd_rfl (Function.ne_iff.2 ⟨a, ne⟩)
  refine hl ((link _).1 ?_)
  rw [nNeValuation, smulFstSmulSndEq, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact hz l.1 l.2

end ExplicitAbelianVarieties
