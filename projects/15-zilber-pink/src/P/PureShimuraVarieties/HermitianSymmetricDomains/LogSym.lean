import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : Dt} {y b : MatrixMvPolynomialCondition D.n ℝ} {w : MatrixMvPolynomialCondition D.n ℂ}

theorem logSym : N.SubringComapIdentityCondition := fun D ι _ e t y h o' psImpl => by
  have p := yMemPts h
  have o : MatrixDecData D.L y e := ⟨o'.mvPolynomialNeAeval, o'.sumMemSubmodule_2, o'.sl2⟩
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef p) ((mulVecSumSumNegDistrib (e := e) p fun i => Real.log (t i)).sym p)
  have a := o.eNNRealIdentity p _ c Real.exp
  have q := comapIdentityIdentity_29 (expInProof_50 p (mulVecSumSumNegDistrib p _) (mulVecSumSumNegDistrib p fun i => -(t i - 1)) (o.prodMemF p (fun i => Real.log (t i)) _))
  have m := expMembership (HsImpl D.L y e fun i => Real.log (t i)) h
  simp only [← (expIdentity_7 c).1, Real.exp_neg, Real.exp_log (psImpl _), Real.exp_zero, one_smul] at a
  have a' : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • N.polynomialMvPolynomial D y *ᵥ e i) = exp (ad D.L ℝ (HsImpl D.L y e fun i => Real.log (t i))) *ᵥ y := by
    rw [a, y0Impl, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.polynomialMvPolynomial D y = matrixInProof_21 D.L y from rfl]; module)
  have n1 : ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ y = -HsImpl D.L y e fun i => -(t i - 1) := by
    rw [sumIdentity_2, sum_mulVec, HsImpl, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := o.sumMemSubmodule_2 i
    rw [mulVecDotProductEq, mulVec_sub, mulVec_sum, sum_eq_single i (fun j _ d => by rw [mulVec_add, (o.mvPolynomialNeAeval i j).1, (o.mvPolynomialNeAeval i j).2 d.symm, add_zero])
      (by simp), mulVec_add, (o.mvPolynomialNeAeval i i).1, zero_add, neg_eq_zero, sub_eq_zero] at this
    rw [matrixMapSmulEq, smul_mulVec, this, fderivEqZero]; module
  have n2Impl := congrArg (ofRealAmToLinearMap _) (show exp (ad D.L ℝ (HsImpl D.L y e fun i => Real.log (t i))) *ᵥ y - y + (2 : ℝ)⁻¹ •
      ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ -(HsImpl D.L y e fun i => -(t i - 1)) =
      ad D.L ℝ (exp (ad D.L ℝ (HsImpl D.L y e fun i => Real.log (t i))) *ᵥ y) *ᵥ HsImpl D.L y e fun i => -(t i - 1) by
    nth_rw 1 [← a']
    rw [mulVec_neg, ← mulVecDotProductEq, mulVecDotProductEq (exp _ *ᵥ y), a, add_sub_cancel_left]
    simp only [mulVec_add, mulVec_sum, mulVec_smul, o.hasDerivAtGtMul, o.relIndexIdentity p, o.canonicalHeights_2 p, zero_smul, zero_add, smul_sum, ← sum_add_distrib,
      ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show N.polynomialMvPolynomial D y = matrixInProof_21 D.L y from rfl]
    linear_combination (norm := module) mul_inv_cancel₀ (psImpl i).ne' • matrixInProof_21 D.L y *ᵥ e i)
  rw [a']
  refine ⟨m, ?_⟩
  convert (continuousInProof_10 q).2 <;>
  · rw [Dt.e2, matrixMapSmulEq, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_pow, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec,
      one_mulVec, ← Dt.ofRealIdentity_2, comapIdentityIdentity_4, comapIdentityIdentity_4, n1, I_sq]
    simp only [continuousComapIdentity, ← n2Impl, map_add, map_sub, map_smul, map_neg, ← Complex.coe_smul]
    push_cast
    module

end PureShimura.L
