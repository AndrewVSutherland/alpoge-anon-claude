import P.EffectiveAbelianVarieties.ThetaNullHeights.HasDerivAtGtIntermediateField
import P.EffectiveAbelianVarieties.ThetaNullHeights.ToFunUpdate

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def toFunUpdate_2 (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem singleEqPow_4 (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add, dotProductMulVecMulVecTransposeEq h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem addIdentity_618 (h : subringMvPolynomial W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ matrixInProof_399 i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := valueNeZero_105 h i
  have e : matrixInProof_399 i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [matrixEqMul_30]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, dotProductMulVecMulVecTransposeEq h.1, single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem jacobiThetaIdentity (h : subringMvPolynomial W) (i : ν) (z : ν → ℂ) : aevalIdentity_4 W z = ∑' m : {m : ν → ℤ // m i = 0},
    ex ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := sumBound_11 h.2
  have hs : Summable fun l : ν → ℤ => ex ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (expGt.mul_left _) fun l => normLeExp_3 (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [aevalIdentity_4, ← (toFunUpdate_2 i).tsum_eq]
  refine ((toFunUpdate_2 i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((toFunUpdate_2 i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [toFunUpdate_2, m.2]
    · simp [toFunUpdate_2, hj]
  simp only [Function.comp_apply, e]
  rw [singleEqPow_4 h.1, addEqMul_2, jacobiTheta₂_term]
  simp only [ex]
  congr 2
  ring

theorem powIdentity_418 (h : subringMvPolynomial W) (i : ν) (z : ν → ℂ) : aevalIdentity_4 W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * ex (-(z i ^ 2 / W i i)) * aevalIdentity_4 (matrixInProof_116 i W) (matrixInProof_399 i W *ᵥ z) := by
  have h0 := valueNeZero_105 h i
  rw [jacobiThetaIdentity h i, jacobiThetaIdentity (siegel h i) i, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : matrixInProof_116 i W *ᵥ x = matrixInProof_399 i W *ᵥ W *ᵥ x := by
    have e := matrixEqUpdate W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, matrixEqMul_30]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : matrixInProof_116 i W i i = -1 / W i i := by simp [matrixInProof_116]
  have e3Impl : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = ex (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [ex]
    congr 1
    ring
  have e4 : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ matrixInProof_399 i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [addIdentity_618 h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, e3Impl, ← mulVec_smul, ← mulVec_add, matrixEqMul_30, matrixEqMul_30,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have e5 := congrArg ex e4
  rw [addEqMul_2, addEqMul_2] at e5
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i) (-1 / W i i)) * e5

theorem oneDivNeZeroPowMul (h : subringMvPolynomial W) (i : ν) :
    (toFunUpdate i).MatrixDetCondition_2 W (matrixInProof_116 i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := valueNeZero_105 h i
  refine ⟨one_div_ne_zero ?_, ⟨matrixInProof_399 i W, ?_, matrixIdentity_780 h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [matrixIdentity_364, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ), cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : nNeValuation 2 (toFunUpdate i).mulMemOfReal = 0 := by
      rw [show (toFunUpdate i).mulMemOfReal = 0 from rfl]
      ext j <;> simp [nNeValuation, weierstrassPIdentity]
    have e1 : ofRealIdentity ((toFunUpdate i).map a).1 = ofRealIdentity a.1 + Pi.single i (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((toFunUpdate i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [ofRealIdentity]
      · simp [ofRealIdentity, hj]
    have e2 : ofRealIdentity a.1 ⬝ᵥ mapsToIdentity W a + -(mapsToIdentity W a i ^ 2 / W i i) =
        ofRealIdentity ((toFunUpdate i).map a).1 ⬝ᵥ matrixInProof_399 i W *ᵥ mapsToIdentity W a := by
      have e3Impl : mapsToIdentity W a i = (W *ᵥ ofRealIdentity a.1) i + a.2 i := rfl
      rw [addIdentity_618 h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, e3Impl, ofRealIdentity, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, algebraicIndependentEqZero, add_zero, intermediateFieldInProof, intermediateFieldInProof, matrixIdentity_780 h, powIdentity_418 h i, ← e2, addEqMul_2]
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero, mul_zero, oneIdentity_14]
    ring

end ExplicitAbelianVarieties
