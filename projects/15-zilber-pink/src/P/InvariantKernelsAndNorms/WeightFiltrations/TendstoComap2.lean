import P.InvariantKernelsAndNorms.WeightFiltrations.TendstoComap
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.WeightFiltrations.CastNonnegSuccLeSucc
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.H
open Matrix Complex Filter Topology
open W (idealEqLog matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA BasisAevalIdentityCondition StarCastGtCondition Bd LinearIndependentEvalCondition)
open N (IsUnitCondition ComapIdentitySubmoduleCondition)
open N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 subalgebraIffAnalyticAt)
open AutomorphicForms.Y (epsilonEpsilonSpec epsilonSpecOfReal matrixEqExp trdegIdentity mulIdentity_6 subringExt_2 castGtIdentity_2 oneIdentity_12 castGtMembership_2 yIdentity_3 analyticAtGt gam)
open AutomorphicForms.P (valuationSubringValuation mulEqArithmeticAction mvPolynomialEqSum)
open U
open scoped N.endInProof
theorem algebraMapMvPolynomial_10 (u : MatrixSubringCondition_9) (algebraMapInProof_10 : MvPolynomialTopCondition_58) (qx : DifferentiableOnTendstoCondition) : MvPolynomialTopCondition_40 := fun n => by
  obtain ⟨c₂, -, algebraMapInProof_10⟩ := algebraMapInProof_10 n
  obtain ⟨c₃, -, ry⟩ := castNonnegSuccLeSucc n
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u (c₂ + (c₃ + 4)) n
  refine ⟨c, fun D X l s d Γ Y t B k κ f v a tt ⟨q, q0, q1Impl, totalDegreeIffEval⟩ mvPolynomialInProof hf b y m oneLtValuation => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + Y + B + k + κ) l s (d.trans (by exact_mod_cast (by omega : X ≤ X + Y + B + k + κ))) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := subringMatrix_3 a
  have natDegreeLeIffCoeffEqZeroCoeffEq : DenMatrixCondition T t := ⟨q, q0, by omega, totalDegreeIffEval⟩
  have e := matrixEqH (by omega) S r.1 natDegreeLeIffCoeffEqZeroCoeffEq m.2
  obtain ⟨P, b', ψ, -, K, eyImpl⟩ := elimEqInl S
  have ex : matrixInProof_6 t *ᵥ x = x := by
    have := inlIdentity_25 (h := -h) r.1 (by rw [mulVec_neg, e]) m.2
    rwa [eyImpl, pNeNatDegree_2] at this
  obtain ⟨s', τ, κ', F, -⟩ := L.lieInProof_9 _ D.L x (L.yMemPts K.1) h ((L.lieInProof_6 D x K.1).2.1.ge S.pt.2.2.1)
  have s0 : 0 < s' := Nat.pos_of_ne_zero fun z => oneLtValuation (by
    subst z
    rw [S.pt.2.2.2, F.sum.trans (Fin.sum_univ_zero _), L.valueEqZero, NormedSpace.exp_zero, one_mulVec]
    exact K.maximalIdealIdentity (by exact_mod_cast t2))
  obtain ⟨a', j, n1, n2Impl⟩ := (algebraMapInProof_10 D l T _ y x h s' τ κ' (by omega) S F).2.2.2 t s0 r tt natDegreeLeIffCoeffEqZeroCoeffEq ex e
  have T2Impl := K.2.1
  have powerSeries : (0 : ℝ) < T ^ 2 := by positivity
  obtain ⟨β, p, p1, p2, -, primrecGtPair⟩ := ry D l a' j (T ^ 2) y m.1 powerSeries (by
    rw [pow_add, mul_assoc, mul_le_iff_le_one_right (by positivity), pow_add] at n2Impl
    rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (powBoundInProof_40 le_rfl T2Impl) (by positivity))
      (matrixIdentity_37 y _ ▸ (addBound_2 m.1).valueNonneg_12 _)).trans n2Impl)
  replace primrecGtPair : ∀ z : ℂ, -2 * T ^ 2 < z.im → ComapIdentitySubmoduleCondition D (G a' (Pi.single j 1) z) y (β z) ∧
      cardEqT D (β z) * ‖D.castGt (G a' (Pi.single j 1) z) y‖ ^ 2 = p z.im * cardEqT D y := fun z h => by rw [singleEqSubringExt]; exact primrecGtPair z h
  clear algebraMapInProof_10 ry u
  obtain ⟨γ, g1, continuousLinearMapInProof⟩ := powLeLam_2 a' j
  obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl, submoduleExpSym⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero v.2.1.ne' g1
  have cm : ∀ z, Commute ((matrixInProof_6 t).map ofReal) (G a' (Pi.single j 1) z) := fun z => by
    have k : Commute ((matrixInProof_6 t).map ofReal) (D.ofRealIdentity_2 (cardIdentity_2 (a'.N j))) := by
      rw [Commute, SemiconjBy, N.AddEqOfEqSubTransposePowTheory.comapIdentityEqOfRealHom_2, ← ofRealIdentity_4, ← ofRealIdentity_4, r.1.2, show matrixInProof_6 t *ᵥ _ = _ from n1]
    rw [singleIdentity_14, singleEqCardIdentity]
    exact ((Commute.one_right _).add_right (k.smul_right _)).add_right (((k.pow_right 2).smul_right _).smul_right _)
  have fx : ∀ z : ℂ, -2 * T ^ 2 < z.im → β z ∈ subgroupRingAut D (matrixInProof_6 t) := fun z hz => ⟨(primrecGtPair z hz).1.1, by
    have k := ((distBound_5 D).2.1 _ r).2
    have A := (mulIdentity_6 auImpl m.1 (lieInProof_4 _ _ z) (primrecGtPair z hz).1 (ofRealInProof r.1)).1 (k _ (primrecGtPair z hz).1.1)
    have B := k y m.1
    rw [m.2] at B
    rw [cm, ← mulIdentity_6 auImpl m.1 (ofRealInProof r.1) B (lieInProof_4 _ _ z)] at A
    exact (trdegIdentity auImpl m.1 (lieInProof_4 _ _ z) A).symm.trans (trdegIdentity auImpl m.1 (lieInProof_4 _ _ z) (primrecGtPair z hz).1)⟩
  have isAdicCompleteIdeal : isAlgebraicIff (γ ^ w) * t = t * isAlgebraicIff (γ ^ w) := Matrix.ext fun i i' => by
    have := congrFun₂ (continuousLinearMapInProof w ▸ cm _ : Commute ((matrixInProof_6 t).map ofReal) (adjoinEqA D (γ ^ w))).eq i i'
    simp only [mul_apply, map_apply, matrixInProof_6, adjoinEqA, isAlgebraicIff, ofReal_ratCast] at this ⊢
    refine Rat.cast_injective (α := ℂ) ?_
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using this.symm
  have g0Impl := pow_nonneg (valuePos_19 m.1).le k
  have key : ∀ z : ℂ, -2 * T ^ 2 < z.im → ‖TopIsAlgebraicCondition a' (Pi.single j 1) k f y z * √(cardEqT D y ^ k)‖ ^ 2 * p z.im ^ k ≤ 1 := fun z hz => by
    rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt g0Impl, mul_assoc, ← mul_pow, mul_comm (cardEqT D y),
      ← (primrecGtPair z hz).2, c3Impl m.1 (primrecGtPair z hz).1, normEqPow_4 m.1 (primrecGtPair z hz).1]
    exact pow_le_one₀ valueNonneg_88 (b _ (fx z hz))
  have w' : (0 : ℝ) < 6 * w := by positivity
  have Q := qx (fun z => TopIsAlgebraicCondition a' (Pi.single j 1) k f y z * √(cardEqT D y ^ k)) (T ^ 2) (6 * w) (Real.exp k) powerSeries w'
    (fun z hz => ((analyticAtInProof_16 m.1 (primrecGtPair z hz).1 hf.1.1).differentiableAt.mul_const _).differentiableWithinAt)
    (fun z hz => congrArg (· * _) (addIdentity_280 m.1 (primrecGtPair z hz).1 (canonicalHeightsMulNonneg submoduleExpSym) (continuousLinearMapInProof w) (hf.2 _ w2Impl isAdicCompleteIdeal _ (fx z hz))))
    (fun z hz => by
      have k1Impl := key z (by linarith)
      rw [hz] at k1Impl
      have k2Impl := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) p2 k) (sq_nonneg _)).trans k1Impl
      rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul] at k2Impl
      refine (abs_le_of_sq_le_sq' (k2Impl.trans ?_) (Real.exp_pos _).le).2
      rw [← Real.exp_one_pow, pow_right_comm]
      exact pow_le_pow_left₀ zero_le_two (by nlinarith [Real.add_one_le_exp 1]) k)
    (by
      have l1 : Tendsto (fun z : ℂ => p z.im ^ k) (comap im atTop) atTop := (tendsto_pow_atTop mvPolynomialInProof.ne').comp (p1.comp tendsto_comap)
      refine squeeze_zero_norm' (a := fun z : ℂ => √((p z.im ^ k)⁻¹)) ?_ (by
        simpa only [Real.sqrt_zero, Pi.inv_apply] using l1.inv_tendsto_atTop.sqrt)
      filter_upwards [l1.eventually_gt_atTop 0, (tendsto_comap (f := im)).eventually_gt_atTop (-2 * T ^ 2)] with z z1Impl z2Impl
      exact Real.le_sqrt_of_sq_le (by rw [inv_eq_one_div, le_div_iff₀ z1Impl]; exact key z z2Impl))
  rw [oneIdentityTrdegIdentityEq _ _ m.1, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.exp_add] at Q
  refine Q.trans (Real.exp_le_exp.2 ?_)
  have k1Impl : (k : ℝ) + κ ≤ T := by exact_mod_cast (by omega : k + κ ≤ T)
  have k2Impl : (w : ℝ) ≤ T := by exact_mod_cast (by have := w1Impl.trans v.2.2; omega : w ≤ T)
  have : (k : ℝ) + κ ≤ 2 * Real.pi * T ^ 2 / (6 * w) := (le_div_iff₀ w').2 (by
    nlinarith [mul_le_mul k1Impl k2Impl w.cast_nonneg T.cast_nonneg, mul_le_mul_of_nonneg_right Real.pi_gt_three.le powerSeries.le])
  linarith
theorem tendstoComap : MvPolynomialTopCondition_123 := fun _ u _ r q _ => algebraMapMvPolynomial_10 u r q
end PureShimura.InvariantKernel.H
