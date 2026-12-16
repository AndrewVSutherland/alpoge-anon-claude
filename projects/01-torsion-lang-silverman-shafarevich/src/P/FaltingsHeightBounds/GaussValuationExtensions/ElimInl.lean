import P.FaltingsHeightBounds.GaussValuationResidues.ExpPoints

noncomputable section
namespace Arithmetic.AbelianHeights.Dual

open ThetaCharacteristics.K AlgebraicNumberSetting AllData ComplexTori.T ChartsAndUniformization subgroupInProof_3 ThetaConstants Matrix ExplicitAbelianVarieties NumberFieldAbelianVarietyCondition_4

theorem elimInl_8 : MatrixAlgebraMapCondition := by
  intro _ g Ω c ε θ minpolyIdentity
  refine ⟨minpolyIdentity.sg, fun M q hM => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a : ZmultiplesCarrier (Fin g), Sum.elim a.1 a.2 = q :=
    ⟨(q ∘ Sum.inl, q ∘ Sum.inr), Sum.elim_comp_inl_inr q⟩
  obtain ⟨κ, -, hκ⟩ := dNeValuationIdentity (M := M) minpolyIdentity.sg (existsEncArr a)
  have val (b) : inlIdentity M Ω (existsEncArr ((M : ℚ)⁻¹ • a)) b = c * algebraMap AlgebraicClosureCarrier ℂ (subIffIdeal M ε θ ((M : ℚ)⁻¹ • a) b) := by
    rw [← RingAutSumUpdateOfMemTheory.intermediateFieldEqInlIdentity, ChartsAndUniformization.subIffIdeal, ChartsAndUniformization.subIffIdeal, map_mul, minpolyIdentity.ex, minpolyIdentity.polynomialMvPolynomial, mul_left_comm]
  have sc : (M : ℝ) • existsEncArr ((M : ℚ)⁻¹ • a) = existsEncArr a := by
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [existsEncArr] <;> field_simp
  choose r hr using fun b : toLexInProof (Fin g) M => sumIdentity_88 b
  refine ⟨fun b => ε (r b) * subIffIdeal M ε θ ((M : ℚ)⁻¹ • a) b, κ * c, funext fun b => ?_⟩
  have idealSpan : valuationIdentity_4 M Ω (existsEncArr a) b = inlIdentity M Ω (existsEncArr ((M : ℚ)⁻¹ • a)) b := by
    rw [valuationIdentityEqIntermediate minpolyIdentity.sg, ← sc]
    rfl
  rw [← dualIdentity, hκ, idealSpan, val, hr, ← minpolyIdentity.ex]
  simp only [Function.comp, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

end Arithmetic.AbelianHeights.Dual
