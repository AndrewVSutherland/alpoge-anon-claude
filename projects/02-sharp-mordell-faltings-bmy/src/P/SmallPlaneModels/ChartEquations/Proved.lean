module
public import P.SmallPlaneModels.BranchClasses.BranchCore
public import P.SmallPlaneModels.ChartEquations.CoordIff

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {k K : Type} [Field k] [Field K] [Algebra k K] {b : CoreBranchComputableGtBranchData s k} {η : s.ArithmeticCarrierCarrier} {x y : K}
  {sc : BranchCarrierCarrier s.σ.g → k}

namespace CoreBranchComputableGtBranchData

theorem valuationLePow_11 (b : CoreBranchComputableGtBranchData s k) (sc : BranchCarrierCarrier s.σ.g → k) (η : s.ArithmeticCarrierCarrier) (x : K) :
    (b.fieldIdentity sc η).coordImpl x = aeval x (b.toAffinePoint_8 η) := rfl

theorem fieldIdentityEqAlgebraMap : (b.fieldIdentity sc η).valueImpl x y (.inr true) =
    algebraMap k K (sc (.inr true)) * aevalAeval x y (b.inlDerivative η) := by
  simp [SubgroupZModOnePointZModPairAddData.valueImpl, fieldIdentity, BasisBranchData.elimInProof_83]

theorem fieldIdentityEqAlgebraMap_3 : (b.fieldIdentity sc η).valueImpl x y (.inr false) = algebraMap k K (sc (.inr false)) * y := by
  simp [SubgroupZModOnePointZModPairAddData.valueImpl, fieldIdentity, BasisBranchData.elimInProof_83]

theorem aevalEqAlgebraMap_63 (D : Derivation k K K) : D (aeval x (b.toAffinePoint_8 η)) =
    algebraMap k K (b.elimBranch η) * aeval x (derivative (b.mvPolynomialZMod η)) * D x := by
  rw [Derivation.map_aeval, toAffinePoint_8, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
    derivative_C, sub_zero, map_mul, aeval_C, smul_eq_mul]

theorem aevalIdentity_65 (h : DPosEtaTopIrredData.AnalyticOnNhdSubfieldCondition b.branch b.core) {q : arithmeticAbelianHeights_3 (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) :
    b.matrixIdentity_3 q = RootParFinrankBoundJacData.arithmeticInProof_24 b.valueImpl q := by
  have hi := h.inverse _ _ hq
  have hNeInProof : b.valueImpl q.2.2.1 - b.valueImpl q.2.2.2 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [matrixIdentity_3, RootParFinrankBoundJacData.arithmeticInProof_24, eq_div_iff hNeInProof, mul_assoc, mul_comm (b.branch _), valueImpl, valueImpl, hi, mul_one]

theorem matrixIdentityEqValue (h : DPosEtaTopIrredData.AnalyticOnNhdSubfieldCondition b.branch b.core) (v : ArithmeticCarrier_5 (Fin s.β.r)) :
    arithmeticInProof_43 b.matrixIdentity_3 v = arithmeticInProof_43 (RootParFinrankBoundJacData.arithmeticInProof_24 b.valueImpl) v := by
  obtain ⟨⟨T, i, j⟩, hij, hiTImpl, hjT⟩ := v
  simp only [arithmeticInProof_43, RootParFinrankBoundJacData.mvPolynomialWittVector_6, RootParFinrankBoundJacData.arithmeticInProof_53]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [aevalIdentity_65 h (Ne.symm hij)]
  · rw [aevalIdentity_65 h (q := (j, i, l, i)) fun e => hl (by rw [show l = i from e]; exact hiTImpl)]

theorem aevalIdentity_215 (h : DPosEtaTopIrredData.AnalyticOnNhdSubfieldCondition b.branch b.core) (v : ArithmeticCarrier_5 (Fin s.β.r)) (x : K) :
    aeval x (b.toAffinePoint_8 (.inr v)) = (aeval x (DPosEtaTopIrredData.monomialCoeff b.branch) - algebraMap k K (b.valueImpl v.1.2.1)) /
      algebraMap k K (b.valueImpl v.1.2.2 - b.valueImpl v.1.2.1) := by
  have hi := h.inverse _ _ (Ne.symm v.2.1)
  have hNeInProof : b.valueImpl v.1.2.2 - b.valueImpl v.1.2.1 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [eq_div_iff ((_root_.map_ne_zero _).2 hNeInProof), toAffinePoint_8, map_mul, aeval_C, map_sub, aeval_C]
  simp only [elimBranch, valuationLtOne_4, mvPolynomialZMod, Sum.elim_inr]
  rw [mul_comm, ← mul_assoc, ← map_mul, valueImpl, valueImpl, hi, map_one, one_mul]

theorem aevalAevalEqAeval_5 (v : ArithmeticCarrier_5 (Fin s.β.r)) (x y : K) :
    aevalAeval x y (b.inlDerivative (.inr v)) = aeval (aeval x (b.toAffinePoint_8 (.inr v))) (arithmeticInProof_43 b.matrixIdentity_3 v) := by
  rw [inlDerivative, aevalAeval_C, aeval_comp]

private theorem LeadingDenominatorCondition.conjNeZero (hb : b.LeadingDenominatorCondition) : b.denom η ≠ 0 := by
  intro h0
  have h1 := hb.nonzero η
  rw [CoeffCondition_11, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

variable (hb : b.LeadingDenominatorCondition) (hxy : TranscendentalTranscendentalMonic x y (b.kerEqIdeal (s.opensInProof_2 η)))
  (hG : aevalAeval x y (derivative (b.kerEqIdeal (s.opensInProof_2 η))) ≠ 0)
include hb hxy

theorem LeadingDenominatorCondition.transcendentalAeval_2 : Transcendental k (aeval x (b.toAffinePoint_8 η)) :=
  (fieldIdentity_6 hb.branch (fun _ => 0) η).transcendentalAeval_2 (s.valuePos_43 η) hxy

theorem LeadingDenominatorCondition.aevalNeZero_73 : aeval (aeval x (b.toAffinePoint_8 η)) (b.denom η) ≠ 0 := fun h0 =>
  hb.conjNeZero (transcendental_iff.1 (hb.transcendentalAeval_2 hxy) _ h0)

theorem LeadingDenominatorCondition.chartRootsAndTraces {t : NumData (BranchCarrierCarrier s.σ.g) s.branchInProof_2 k}
    (ht : t.MonicEqnRangeNumData (b.fieldIdentity sc η) s.σ.irredInProof (s.elimInProof_23 η)) :
    t.ValuationConditionConjCondition (aeval x (b.toAffinePoint_8 η)) ((b.fieldIdentity sc η).valueImpl x y) :=
  ((NumData.coordIff_3 (fieldIdentity_6 hb.branch sc η) (by have := DepTauCardDepData.twoLeUnfoldLe s.σ; omega)
    (s.valuePos_43 η) hxy (hb.conjNeZero)).1 ht).2

private theorem LeadingDenominatorCondition.aevalAevalEqAlgebraMap_9 :
    aevalAeval x y (b.polynomialMvPolynomial_7 η) * (aevalAeval x y (derivative (b.kerEqIdeal (s.opensInProof_2 η))) ^ s.σ.irredInProof *
      aeval x (derivative (b.mvPolynomialZMod η))) = algebraMap k K (b.finrankExp_2 η) * aevalAeval x y (b.inlDerivative η) *
        aeval (aeval x (b.toAffinePoint_8 η)) (b.denom η) := by
  have h := map_dvd (aevalAeval x y) (hb.polynomialMvPolynomial_7 η)
  rw [hxy.aeval_eq_zero, zero_dvd_iff, map_sub, sub_eq_zero] at h
  simpa only [map_mul, map_pow, aevalAeval_C, aeval_C, aeval_comp] using h

include hG

theorem LeadingDenominatorCondition.aevalAevalNeZero_3 : aevalAeval x y (b.inlDerivative η) ≠ 0 := by
  rcases η with c | v
  · show aevalAeval x y (derivative (b.kerEqIdeal c) ^ s.σ.irredInProof) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ hG
  · rw [aevalAevalEqAeval_5]
    refine fun h0 => ?_
    have hp := transcendental_iff.1 (hb.transcendentalAeval_2 hxy) _ h0
    simp only [arithmeticInProof_43, RootParFinrankBoundJacData.mvPolynomialWittVector_6, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hp
    obtain ⟨l, hl⟩ := hp
    unfold RootParFinrankBoundJacData.arithmeticInProof_53 at hl
    split_ifs at hl
    · exact X_sub_C_ne_zero _ hl
    · have := congrArg (coeff · 0) hl
      simp at this

theorem LeadingDenominatorCondition.aevalNeZero_22 {D : Derivation k K K} (hD : D x ≠ 0) :
    D (aeval x (b.toAffinePoint_8 η)) ≠ 0 := by
  have hunit : b.finrankExp_2 η * b.elimBranch η = 1 := (fieldIdentity_6 hb.branch (fun _ => 0) η).unit
  have hρ : b.finrankExp_2 η ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  have integrableInProof_22 : b.elimBranch η ≠ 0 := right_ne_zero_of_mul_eq_one hunit
  have hr : aevalAeval x y (b.polynomialMvPolynomial_7 η) * (aevalAeval x y (derivative (b.kerEqIdeal (s.opensInProof_2 η))) ^
      s.σ.irredInProof * aeval x (derivative (b.mvPolynomialZMod η))) ≠ 0 := by
    rw [hb.aevalAevalEqAlgebraMap_9 hxy]
    exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hρ) (hb.aevalAevalNeZero_3 hxy hG))
      (hb.aevalNeZero_73 hxy)
  rw [aevalEqAlgebraMap_63]
  exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 integrableInProof_22) (right_ne_zero_of_mul (right_ne_zero_of_mul hr))) hD

theorem LeadingDenominatorCondition.fieldIdentityEqAlgebraMap_2 (D : Derivation k K K) (i : BranchCarrier s.σ.g) {h : K}
    (hh : aevalAeval x y (b.polynomialMvPolynomial_4 (s.opensInProof_2 η) (s.basis i)) * D x ^ i.1.1 =
      h * aevalAeval x y (derivative (b.kerEqIdeal (s.opensInProof_2 η))) ^ (i.1.1 * s.σ.irredInProof)) :
    (b.fieldIdentity sc η).valueImpl x y (.inl i) * D (aeval x (b.toAffinePoint_8 η)) ^ i.1.1 =
      algebraMap k K (sc (.inl i)) * h * aevalAeval x y (b.inlDerivative η) ^ i.1.1 := by
  have hunit : b.finrankExp_2 η * b.elimBranch η = 1 := (fieldIdentity_6 hb.branch (fun _ => 0) η).unit
  have hDd := hb.aevalNeZero_73 hxy (η := η)
  have he := hb.aevalAevalEqAlgebraMap_9 hxy
  set Dd := aeval (aeval x (b.toAffinePoint_8 η)) (b.denom η)
  set TopSubringTopEquivLeftInvEqRightData := aevalAeval x y (derivative (b.kerEqIdeal (s.opensInProof_2 η)))
  set cof := aevalAeval x y (b.polynomialMvPolynomial_7 η)
  set P := aeval x (derivative (b.mvPolynomialZMod η))
  set μ := aevalAeval x y (b.inlDerivative η)
  have key : TopSubringTopEquivLeftInvEqRightData ^ s.σ.irredInProof * (cof * algebraMap k K (b.elimBranch η) * P / Dd) = μ := by
    rw [← mul_div_assoc, div_eq_iff hDd]
    calc TopSubringTopEquivLeftInvEqRightData ^ s.σ.irredInProof * (cof * algebraMap k K (b.elimBranch η) * P)
        = algebraMap k K (b.elimBranch η) * (cof * (TopSubringTopEquivLeftInvEqRightData ^ s.σ.irredInProof * P)) := by ring
      _ = algebraMap k K (b.finrankExp_2 η * b.elimBranch η) * μ * Dd := by rw [he, map_mul]; ring
      _ = μ * Dd := by rw [hunit, map_one, one_mul]
  have hvImpl : (b.fieldIdentity sc η).valueImpl x y (.inl i) =
      algebraMap k K (sc (.inl i)) * aevalAeval x y (b.polynomialMvPolynomial_4 (s.opensInProof_2 η) (s.basis i)) * cof ^ i.1.1 /
        Dd ^ i.1.1 := by
    rw [SubgroupZModOnePointZModPairAddData.valueImpl, valuationLePow_11]
    simp [fieldIdentity, BasisBranchData.elimInProof_83, Dd, cof, mul_assoc]
  rw [hvImpl, aevalEqAlgebraMap_63, ← key]
  calc algebraMap k K (sc (.inl i)) * aevalAeval x y (b.polynomialMvPolynomial_4 (s.opensInProof_2 η) (s.basis i)) * cof ^ i.1.1 /
        Dd ^ i.1.1 * (algebraMap k K (b.elimBranch η) * P * D x) ^ i.1.1
      = algebraMap k K (sc (.inl i)) * (aevalAeval x y (b.polynomialMvPolynomial_4 (s.opensInProof_2 η) (s.basis i)) * D x ^ i.1.1) *
          (cof * algebraMap k K (b.elimBranch η) * P / Dd) ^ i.1.1 := by ring
    _ = _ := by rw [hh, mul_comm (i.1.1 : ℕ), pow_mul]; ring

end CoreBranchComputableGtBranchData

end Arithmetic.CurveReduction
