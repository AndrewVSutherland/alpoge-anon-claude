import Mathlib
import P.EllipticTranscendence.PeriodLattices.IsCMConditionCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.C

noncomputable section

namespace MaxSynthPendingDepthToValuationTheory

open Polynomial IntermediateField

def mvPolynomialInProof_209 {r : ℕ} (Ψ : Polynomial (Polynomial AlgebraicNumbersImpl)) : MvPolynomial (Fin r ⊕ Fin 2) AlgebraicNumbersImpl :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
    (MvPolynomial.X (Sum.inr 1)) Ψ

theorem mvPolynomialEqEval_6 {r : ℕ} (v : Fin r ⊕ Fin 2 → ℂ) (Ψ : Polynomial (Polynomial AlgebraicNumbersImpl)) :
    MvPolynomial.aeval v (mvPolynomialInProof_209 Ψ) = evalEval (v (Sum.inr 0)) (v (Sum.inr 1)) (polynomialInProof_11 AlgebraicNumbersImpl Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
        (MvPolynomial.X (Sum.inr 1)))) =
      (Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (polynomialInProof_11 AlgebraicNumbersImpl) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
            (MvPolynomial.X (Sum.inr 1)))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (polynomialInProof_11 AlgebraicNumbersImpl)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [polynomialInProof_11]
        · simp [polynomialInProof_11]
      exact RingHom.congr_fun h2 q
    · simp [polynomialInProof_11]
  have := RingHom.congr_fun key Ψ
  simpa [mvPolynomialInProof_209, Polynomial.coe_evalEvalRingHom] using this

theorem isCM (hG0Impl : EvalEvalCondition) (complexInProof_24 : JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5) (hJImpl : JInvariantUnlikelyIntersections.J.IsCMCondition_3) (c' x : ℂ) (hc' : IsCMImpl c')
    (hint : IsIntegral ℚ c') (hx : aeval x (minpoly ℚ c') = 0) : IsCMImpl x := by
  have : FiniteDimensional ℚ ℚ⟮c'⟯ := adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic ℚ ℚ⟮c'⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮c'⟯
  have oneLeExpExp : x ∈ (minpoly ℚ c').aroots ℂ := Polynomial.mem_aroots.2 ⟨minpoly.ne_zero hint, hx⟩
  let ι' : ℚ⟮c'⟯ →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hint).symm ⟨x, oneLeExpExp⟩
  obtain ⟨σ, hσ⟩ := hG0Impl.1 ℚ ℚ⟮c'⟯ (ℚ⟮c'⟯).val ι'
  have cardInProof_127 : σ c' = x := by
    have h1 : σ ((ℚ⟮c'⟯).val (AdjoinSimple.gen ℚ c')) = ι' (AdjoinSimple.gen ℚ c') := by
      exact DFunLike.congr_fun hσ (AdjoinSimple.gen ℚ c')
    have h2 : ι' (AdjoinSimple.gen ℚ c') = x :=
      algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint ⟨x, oneLeExpExp⟩
    rw [h2] at h1
    simpa using h1
  obtain ⟨N, hN, hm⟩ := (hJImpl c').1 hc'
  have h2 := complexInProof_24 (σ : ℂ →+* ℂ) N c' c' hm
  simp only [RingHom.coe_coe, cardInProof_127] at h2
  exact (hJImpl x).2 ⟨N, hN, h2⟩

theorem powBoundInProof_624 {c κ f M : ℝ} (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hf : 1 ≤ f) (hfM : f ≤ M) :
    c * f ^ κ ≤ c * M ^ κ :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hfM (by linarith)) (by linarith)

theorem powIdentity_394 (m : ℕ) (κ : ℝ) : ((m : ℝ) ^ 2) ^ κ = (m : ℝ) ^ (2 * κ) := by
  rw [Real.rpow_mul (Nat.cast_nonneg m), Real.rpow_two]

theorem isIntegralInProof_37 (z : ℂ) (hz : z ∈ algebraicClosure ℚ ℂ) : IsIntegral ℚ z :=
  (mem_algebraicClosure_iff.1 hz).isIntegral

end MaxSynthPendingDepthToValuationTheory

open Polynomial IntermediateField in
theorem submoduleMatrix_126 : MatrixIsCMConditionCondition := by
  intro hMatrixBound_2 hC3 submoduleMatrix_21 hG0Impl complexInProof_24 hHyNPosIdentity coeEvalRingHom hOfFun B
  obtain ⟨κ, hκ, locInProof_63⟩ := coeEvalRingHom B
  refine ⟨κ, hκ, fun A hA1 hU => ?_⟩
  obtain ⟨c, hc, hF⟩ := locInProof_63 A hA1 hU
  refine ⟨c, hc, fun r t ht m => ⟨?_, ?_⟩⟩
  · intro x y N hxa hya hdx hdy isCM_5 hmodImpl
    classical
    have hfin := hMatrixBound_2 A B hA1 hU m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact isCM_5 (MaxSynthPendingDepthToValuationTheory.isCM hG0Impl complexInProof_24 hHyNPosIdentity c' x hc'.1 (MaxSynthPendingDepthToValuationTheory.isIntegralInProof_37 c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd hmodImpl (notImPosUpperHalfPlane _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := hC3 N hN
    have hxy := (hΨ x y).1 hmodImpl
    obtain ⟨a, x', y', hEvalNeAevalEqEval, hSubEqValuation, hValuationSubringEqLeOfLt, hP⟩ := submoduleMatrix_21 r t ht m x y hxa hya hdx hdy b hbx
    have discriminantInProof_6 : DiscriminantCondition N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (MaxSynthPendingDepthToValuationTheory.mvPolynomialInProof_209 (Ψ j)) (by
        rw [MaxSynthPendingDepthToValuationTheory.mvPolynomialEqEval_6]
        simpa using hxy j)
      rw [MaxSynthPendingDepthToValuationTheory.mvPolynomialEqEval_6] at h1
      simpa using h1
    have hIsCMEqBy : ¬ IsCMImpl (x' : ℂ) := by
      intro hcmImpl
      apply hEvalNeAevalEqEval
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨hcmImpl, x'.2, hSubEqValuation⟩
    have hix := MaxSynthPendingDepthToValuationTheory.isIntegralInProof_37 (x' : ℂ) x'.2
    have hOneDivPosIdentity := MaxSynthPendingDepthToValuationTheory.isIntegralInProof_37 (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional hOneDivPosIdentity
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) hIsCMEqBy discriminantInProof_6
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank hOneDivPosIdentity]
      exact Nat.mul_le_mul hSubEqValuation hValuationSubringEqLeOfLt
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← MaxSynthPendingDepthToValuationTheory.powIdentity_394]
    refine MaxSynthPendingDepthToValuationTheory.powBoundInProof_624 hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx hcmImpl
    obtain ⟨inlInr_2, inlInr, hm0⟩ := (hHyNPosIdentity x).1 hcmImpl
    have hAlgebraicClosureEqInlInr : x ∈ algebraicClosure ℚ ℂ := hOfFun inlInr_2 inlInr x hm0
    have hDLtQ := isAlgebraicIntermediateField_4 submoduleMatrix_21 r t ht m x hAlgebraicClosureEqInlInr hdx
    have hix := MaxSynthPendingDepthToValuationTheory.isIntegralInProof_37 x hAlgebraicClosureEqInlInr
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, hMulIdentityEqSqrt, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) hcmImpl
    refine ⟨N, hN2, hMulIdentityEqSqrt.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have hd1Impl : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hd1Impl.trans hDLtQ
    refine (MaxSynthPendingDepthToValuationTheory.powBoundInProof_624 (M := (m : ℝ)) hc hκ (by exact_mod_cast hd1Impl)
      (by exact_mod_cast hDLtQ)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by linarith)

end

end JInvariantUnlikelyIntersections.C
