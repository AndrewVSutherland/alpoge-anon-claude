import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : ArithmeticGaussianGeometry} {q : Nat.Primes}

private theorem distBound_95 (m : ℕ) (y y' : A.M.F) :
    dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.pl q).integralIdentityIdentity _ _).1.trans ?_
  rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.distIdentity, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2Filtration.distBound_2 (A.pl q).totalRank_eq_one y y') (Nat.cast_nonneg m)

private theorem distBound_99 (g : subgroupEquiv) (m : ℕ) (y : A.M.F) :
    dist (g • (A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.pl q).isUnitIffEval ((m : ℝ≥0) • y) = (A.pl q).isUnitIffEval ((m : ℝ≥0) • (g • y)) :=
    (ArithmeticGaussianGeometry.placeEq (A := A) q g ((m : ℝ≥0) • y) y ((A.pl q).isUnitIffEval y)).1.symm.trans
      (congrArg (A.pl q).isUnitIffEval (A.toGaussianGeometry.subgroupEquivNatAbsEq g (m : ℝ≥0) y))
  rw [h]
  exact distBound_95 m (g • y) y

theorem depLoc : DepConditionCondition_9 := by
  intro varArithmetic liouvilleInProof liouvilleInProof_4 liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3 liouvilleInProof_13 liouvilleInProof_14
  intro A d n ι _ _ K dep τ hK hS R q m hG
  have hDepIdentity_6 := liouvilleInProof K dep τ hK hS
  have fderivInProof_19 := liouvilleInProof_4 K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hbig : ∀ α, K.realInProof_2 ≤ logHeightLeFinrank_2 K dep α := fun α => (hDepIdentity_6.size α).2
  have hfam : FamImpl K.S R.Z (10 * K.π) 0 :=
    (liouvilleInProof_44 K hK R.Z R.Z (logHeightLeFinrank_2 K dep) 1 R.hElimGt hbig hDepIdentity_6.card.1).2.1
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.powBoundInProof_13 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have hLeRflIdentity_3 : 1 ≤ K.erImpl 60 := hK.oneBound_7 le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := liouvilleInProof_14 K dep τ hK hS q R.Z ((A.pl q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.erImpl 59) hloc (div_nonneg hK.arithmeticOrder.1.le (hK.powStrictBound_2 20).le)
      (mul_nonneg hm (hK.valuePos_4 59).le) hG.step
    have hB := (liouvilleInProof_13 R.Z ((A.pl q).isUnitIffEval ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.mvPolynomialEqAeval q m) hL
    have h5 := liouvilleInProof_3 K hK R.Z (aevalEqCoeff K dep τ) (depInProof_5 K dep τ) R.y₀ R.yp (K.erImpl 60) (K.erImpl 60) 100 100 1 1
      hfam R.depInProof_9 R.toPDet.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erImpl 60 + K.erImpl 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, fderivInProof_19.topIdentity]
    have hd : dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (R.mvPolynomialEqAeval q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erImpl 60 + K.erImpl 60 + 1)) :=
      (distBound_95 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.erImpl 59) = m * K.erImpl 44 := by
      rw [mul_left_comm, hK.powIdentity_4 (a := 15) (i := 44) (j := 59) (by norm_num)]
    have hQ2Impl : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.powLeF (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.erImpl 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erImpl 60 + K.erImpl 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have hLogIdentity_13 : K.erImpl 44 ≤ K.lam := (hK.powLePowOfLeOneInvPosLe (i := 0) (j := 44) (by norm_num)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
      have relIndexInProof_2 : K.erImpl 60 ≤ K.lam := (hK.powLePowOfLeOneInvPosLe (i := 0) (j := 60) (by norm_num)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right hQ2Impl hK.lamStrictBound.le
      linarith [hK.lamBound_3]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.powIdentity_15 K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.powLeF (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.arithmeticOrder.1.le (by norm_num) (by linarith)
    refine (liouvilleInProof_13 R.Z (R.mvPolynomialEqAeval q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have hmuImpl := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, hmuImpl]
  ·
    intro g hoff
    have hElimIdentity_7 : LocMeasureCondition (R.Z ∘ Sum.inl) (logHeightLeFinrank_2 K dep ∘ Sum.inl) 0 :=
      varArithmetic.var.1 R.Z (logHeightLeFinrank_2 K dep) 0 R.hElimGt ⟨Sum.inl, Sum.inl_injective⟩
    have hFamIdentity_2 : FamImpl K.S (R.Z ∘ Sum.inl) (10 * K.π) 0 :=
      (liouvilleInProof_44 K hK (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) (logHeightLeFinrank_2 K dep ∘ Sum.inl) 1 hElimIdentity_7
        (fun α => hbig (Sum.inl α)) hDepIdentity_6.card.2.1).2.1
    have h1 := (liouvilleInProof_2 K hK (DepMatrixCarrier K dep)).mv (R.Z ∘ Sum.inl) (rangeInclusionDep K dep τ) R.y₀ (K.erImpl 60) 100 1 g
      (fun α => hloc (Sum.inl α)) R.inlDep
    have h2 := (liouvilleInProof_2 K hK (DepMatrixCarrier K dep)).off _ _ _ _ _ 99 _ hoff h1
    have h3 := liouvilleInProof_3 K hK (R.Z ∘ Sum.inl) (rangeInclusionDep K dep τ) (rangeInclusionDep K dep τ) (g • R.y₀) R.y₀ (K.erImpl 60) (K.erImpl 60)
      99 100 1 1 hFamIdentity_2 h2 R.inlDep (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.erImpl 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (distBound_99 g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := liouvilleInProof_3 K hK R.Z (aevalEqCoeff K dep τ) (aevalEqCoeff K dep τ) R.y₀ R.y₀ (K.erImpl 60) (K.erImpl 60) 100 100 1 1
      hfam R.depInProof_9 R.depInProof_9 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ radius R.y₀.shiftByNegFirstMoment := by
      have h := dist_nonneg (x := (A.pl q).isUnitIffEval R.y₀) (y := L2Point.o)
      rwa [GeometryPlace.distIdentity_5] at h
    have hgd : 0 ≤ valuationLtOne K.S (aevalEqCoeff K dep τ) 0 := Real.sqrt_nonneg _
    have differentiableOnEqExp : 0 ≤ Real.log (q : ℕ) := Real.log_natCast_nonneg _
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.logDetEqMax.1]
    have hLamIdentity_6 : K.erImpl 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J := by
      refine mul_le_mul_of_nonneg_right ?_ hK.valuePos_3.le
      have h1 : K.erImpl 73 ≤ K.lam := (hK.powLePowOfLeOneInvPosLe (i := 0) (j := 73) (by norm_num)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
      have h2 := hK.powLeF (i := 0) (j := 8) (by norm_num)
      rw [pow_zero, mul_one] at h2
      nlinarith [hK.lamStrictBound]
    unfold LogDistCondition DepSubmoduleSubgroupEquivDepData.mvPolynomialEqAeval
    rw [GeometryPlace.distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * radius R.y₀.shiftByNegFirstMoment) = (m * Real.log (q : ℕ)) * radius R.y₀.shiftByNegFirstMoment := by ring
      _ ≤ K.L * radius R.y₀.shiftByNegFirstMoment := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (valuationLtOne K.S (aevalEqCoeff K dep τ) 0 + K.erImpl 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.valuePos_8.le
      _ = K.L * valuationLtOne K.S (aevalEqCoeff K dep τ) 0 + K.erImpl 73 * K.J := by rw [mul_add, RealDepData.LamLowDepData.mulEqAdd_2]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by linarith [fderivInProof_19.all]

end Arithmetic.E.RuleSystemTransfer
