import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull

set_option autoImplicit false
noncomputable section
open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace ProjectiveVarieties.Hodge
namespace EvalEvalCondition
variable {n : ℕ}

theorem analyticAtGtPolynomial (X : E n →L[ℝ] E n) (w : E n) : normLeSingle X w = (1 / 2 : ℝ) • (X w + I • X (I • w)) := rfl

theorem smImpl {A : E n →L[ℝ] E n} (h : MatrixSingleCondition A) (c : ℂ) (w : E n) : A (c • w) = c • A w := by
  have e : ∀ y : E n, c • y = c.re • y + c.im • I • y := fun y => by
    conv_lhs => rw [← re_add_im c, add_smul, mul_smul]
    rfl
  rw [e, map_add, map_smul, map_smul, h, ← e]

theorem valuationStrictBound {A : E n →L[ℝ] E n} (h : MatrixSingleCondition A) (w : E n) : A w = arithmeticEqMvPolynomial A *ᵥ w := by
  have e : w = ∑ j, w j • (Pi.single j 1 : E n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_lhs => rw [e, map_sum]
  simp [smImpl h, arithmeticEqMvPolynomial, mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem vandermondeGtDet {A : E n →L[ℝ] E n} (h : MatrixSingleCondition A) : A.det = ‖(arithmeticEqMvPolynomial A).det‖ ^ 2 := by
  have e : (A : E n →ₗ[ℝ] E n) = (toLin' (arithmeticEqMvPolynomial A)).restrictScalars ℝ := LinearMap.ext fun w => valuationStrictBound h w
  rw [ContinuousLinearMap.det, e, LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, normSq_eq_norm_sq]

theorem matrixMvPolynomial {A : E n →L[ℝ] E n} (h : MatrixSingleCondition A) (B : E n →L[ℝ] E n) : arithmeticEqMvPolynomial (A ∘L B) = arithmeticEqMvPolynomial A * arithmeticEqMvPolynomial B :=
  Matrix.ext fun i j => congrFun (valuationStrictBound h (B (Pi.single j 1))) i

theorem supportEqUpdate (J : FlipCondition n) : (J.map (starRingEnd ℂ)).det = starRingEnd ℂ J.det := ((starRingEnd ℂ).map_det J).symm

theorem addBound_2 (J : FlipCondition n) : (J.map (starRingEnd ℂ))ᴴ = Jᵀ := by
  ext i j
  simp

def aevalEquivEqMinpoly (J : FlipCondition n) : E n →L[ℝ] E n := (LinearMap.toContinuousLinearMap (toLin' J)).restrictScalars ℝ
theorem mulVecSmulContinuousLinearMapEq (J : FlipCondition n) (w : E n) : aevalEquivEqMinpoly J w = J *ᵥ w := rfl
theorem mulVecSmulContinuousLinearMap (J : FlipCondition n) : MatrixSingleCondition (aevalEquivEqMinpoly J) := fun y => mulVec_smul J I y
theorem jIdentity_19 (J : FlipCondition n) : arithmeticEqMvPolynomial (aevalEquivEqMinpoly J) = J := by
  ext i j
  simp [arithmeticEqMvPolynomial, mulVecSmulContinuousLinearMapEq]
theorem linearMapEqAlgHom {J K : FlipCondition n} (h : J * K = 1) : aevalEquivEqMinpoly J ∘L aevalEquivEqMinpoly K = .id ℝ _ := ContinuousLinearMap.ext fun w => by
  show J *ᵥ K *ᵥ w = w
  rw [mulVec_mulVec, h, one_mulVec]

open scoped MatrixOrder in
theorem rtImpl {g : FlipCondition n} (h : g.PosDef) : ∃ B : FlipCondition n, g = Bᴴ * B := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.posSemidef.nonneg

end EvalEvalCondition
open EvalEvalCondition

theorem continuousLinearMapMapSmul : DetPullCondition := by
  intro n
  refine ⟨fun A h => ⟨vandermondeGtDet h, valuationStrictBound h, matrixMvPolynomial h, fun X => ⟨?_, ?_⟩, ?_, fun g => ⟨fun B => ?_, fun w => ?_, ?_, fun p d => ?_⟩⟩,
    fun g p => ?_, fun a X Y => ⟨?_, ?_⟩⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    show normLeSingle _ w = A (normLeSingle X w)
    rw [analyticAtGtPolynomial, analyticAtGtPolynomial, A.map_smul, A.map_add, h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    show normLeSingle _ w = normLeSingle X (A w)
    rw [analyticAtGtPolynomial, analyticAtGtPolynomial, ← h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [analyticAtGtPolynomial, h, smul_smul, I_mul_I]
    simp
  · simp only [pull, matrixMvPolynomial h, transpose_mul, Matrix.map_mul, Matrix.mul_assoc]
  · have e : star (arithmeticEqMvPolynomial A *ᵥ w) = (arithmeticEqMvPolynomial A).map (starRingEnd ℂ) *ᵥ star w := by
      ext i
      simp [mulVec, dotProduct]
    rw [starInProof, starInProof, pull, valuationStrictBound h, e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  · rw [pull, det_mul, det_mul, det_transpose, supportEqUpdate, vandermondeGtDet h, ← normSq_eq_norm_sq, ← mul_conj]
    ring
  · rw [pull, ← addBound_2]
    refine p.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun e => d ?_)))
    rw [supportEqUpdate, map_eq_zero] at e
    rw [vandermondeGtDet h, e, norm_zero, zero_pow two_ne_zero]
  · have d := p.det_pos
    obtain ⟨B, rfl⟩ := rtImpl p
    have d0 : (B.map (starRingEnd ℂ)).det ≠ 0 := fun e => by
      rw [supportEqUpdate, map_eq_zero] at e
      rw [det_mul, e, mul_zero] at d
      exact d.ne rfl
    have u := isUnit_iff_ne_zero.2 d0
    refine ⟨(Complex.pos_iff.1 d).1, Complex.ext rfl (Complex.pos_iff.1 d).2.symm, aevalEquivEqMinpoly (B.map (starRingEnd ℂ)), aevalEquivEqMinpoly (B.map (starRingEnd ℂ))⁻¹,
      mulVecSmulContinuousLinearMap _, mulVecSmulContinuousLinearMap _, linearMapEqAlgHom (mul_nonsing_inv _ u), linearMapEqAlgHom (nonsing_inv_mul _ u), ?_, ?_⟩
    · rw [vandermondeGtDet (mulVecSmulContinuousLinearMap _), jIdentity_19]
      exact pow_pos (norm_pos_iff.2 d0) 2
    · rw [pull, jIdentity_19, Matrix.mul_one]
      congr 1
      ext i j
      simp
  · refine ContinuousLinearMap.ext fun w => ?_
    show normLeSingle _ w = a • normLeSingle X w + normLeSingle Y w
    rw [analyticAtGtPolynomial, analyticAtGtPolynomial, analyticAtGtPolynomial]
    ext i
    simp only [_root_.add_apply, _root_.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, real_smul]
    ring
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [analyticAtGtPolynomial, analyticAtGtPolynomial, analyticAtGtPolynomial, smul_smul I I w, I_mul_I, neg_one_smul, map_neg]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, real_smul]
    push_cast
    linear_combination (-4⁻¹ * X w i) * I_mul_I

end ProjectiveVarieties.Hodge
