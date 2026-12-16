import P.FaltingsHeightBounds.GaussValuationResidues.MonotoneFactorialCondition
import P.EffectiveAbelianVarieties.LangSilvermanBound.FactorialRange
import P.EffectiveAbelianVarieties.RiemannForms.Factorial
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ExistsNumberField
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.CastGtNeSec
import P.EffectiveAbelianVarieties.LangSilvermanBound.Factorial

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open AlgebraicNumberSetting AllData ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero NumberField Module Height BotLtDvdMulTheory ExplicitAbelianVarieties

namespace MonotoneFactorialCondition

theorem mulLeAdd_77 {G ε h D x w c c' d : ℝ} (hd : 1 ≤ d) (hG : 0 ≤ G) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hw : 0 ≤ w) (hc : 0 ≤ c) (hcc : c ≤ c') (h₁ : 2 * h ≤ (G + ε) * D + c) (h₂ : D / d ≤ x + w) :
    2 * h / d ≤ (G + ε) * x + ((G + 1) * w + c') := by
  have e₁ : 2 * h / d ≤ (G + ε) * (D / d) + c / d := by
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right h₁ (by linarith)
  have e₂ : (G + ε) * (D / d) ≤ (G + ε) * (x + w) := mul_le_mul_of_nonneg_left h₂ (by linarith)
  have e₃ : c / d ≤ c := div_le_self hc hd
  have e₄ : (G + ε) * w ≤ (G + 1) * w := mul_le_mul_of_nonneg_right (by linarith) hw
  rw [mul_add] at e₂
  linarith

theorem rulesInProof_9 {g R : ℕ} {W : Matrix (Fin g) (Fin g) ℂ} {H H' : ℝ} (h : GroundNumberFieldCondition_3 W R H) (le : H ≤ H') :
    GroundNumberFieldCondition_3 W R H' := fun L _ _ i y hy => (h L i y hy).trans le

end MonotoneFactorialCondition

open MonotoneFactorialCondition in
theorem toOverGrp_2 : MonotoneFactorialCondition := by
  intro hEqInProof_38 coeUnitOfCoprime hAlg eReal_12 hzInProof_2 dimInProof_30 M₁ R C hC hθ hR n K _ A
  let B : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom
  letI := e.toAlgebra
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨M, _, X, π, factorialBoundIdentity⟩ := existsNumberField (g := A.dim) (comapIffValuation B) hε rfl
  obtain ⟨W, φ, l, z, lift, mvPolynomialDvdAeval⟩ := coeUnitOfCoprime K M (comapIffValuation B) e ε A.dim X π factorialBoundIdentity
  obtain ⟨m, u, m0, aevalIdentity, ker⟩ := eReal_12 K M A ε A.dim X π factorialBoundIdentity
  obtain ⟨c, θ, minpolyIdentity, -⟩ := z.castGtNeSec
  obtain ⟨T, hT⟩ := hzInProof_2 A.dim l X.Ω W π.ker φ u.ker X.minpolyIdentity.sg z.sg z.iso z.gEqInl mvPolynomialDvdAeval
    (fun w hw => aevalIdentity.low w hw) ker
  have hMinpolyIdentityIdentity_3 : SiegelAlgebraMapCondition W := hAlg _ W c ε θ minpolyIdentity
  refine ⟨e.toAlgebra, X.Ω, m, u, W, T, m0, hAlg _ X.Ω X.c ε X.θ X.minpolyIdentity, hMinpolyIdentityIdentity_3, aevalIdentity, hT, fun S good => ?_⟩
  obtain ⟨intermediateFieldFrame, h8Impl, hdivImpl⟩ := hR A.dim n
  have hDimIdentity_22 : GaloisIsCommMonObjOfIsProperOfTheory.dim B = A.dim := rfl
  obtain ⟨L, _, y, rfl, deg, le, existsMvPolynomialTotalDegree⟩ := liftNumberField_2 (A := B)
    (n := A.dim + R A.dim n + finrank ℚ K) (S := S) (Nat.le_add_left _ _) (by omega) intermediateFieldFrame.ne' (by omega) h8Impl
    (fun w hw γ ⟨F, h⟩ k Q nd => good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
      ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ k Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) k).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => lift γ ⟨b, a⟩
  obtain ⟨v, hvImpl, -⟩ := y.logHeightIdentity_4 intermediateFieldFrame.ne'
  have h₁ := (hθ (8 * A.dim) n).2 (R A.dim n) intermediateFieldFrame hdivImpl y.Ω y.pNeEval _ y.i v hvImpl
  have h₂ := logBound_193 K L _ S le deg existsMvPolynomialTotalDegree
  have hNeInProof : expInProof (R A.dim n) y.Ω ≠ 0 := fun h0 =>
    (hEqInProof_38 (8 * A.dim) (R A.dim n) intermediateFieldFrame y.Ω (even_iff_two_dvd.2 (dvd_trans (by norm_num) h8Impl)) hMinpolyIdentityIdentity_3).1 0 h0
  refine rulesInProof_9 (dimInProof_30 _ _ y.Ω _ y.i v hNeInProof hvImpl) ?_
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.2 finrank_pos
  have hCm := hC (show 8 * A.dim + n + R A.dim n + finrank ℚ L ≤
    8 * A.dim + n + R A.dim n + factorialInProof_4 (A.dim + R A.dim n + finrank ℚ K) by omega)
  have e₈ : ((8 * A.dim : ℕ) : ℝ) / 2 = 4 * A.dim := by push_cast; ring
  simp only [e₈] at h₁
  have key := mulLeAdd_77 hd (by positivity) (by positivity)
    (div_le_self zero_le_one (le_add_of_nonneg_left n.cast_nonneg)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_le.2 hCm) h₁ h₂
  exact key.trans_eq (by simp only [factorialInProof_95]; push_cast; ring)

end Arithmetic.AbelianHeights.Dual
