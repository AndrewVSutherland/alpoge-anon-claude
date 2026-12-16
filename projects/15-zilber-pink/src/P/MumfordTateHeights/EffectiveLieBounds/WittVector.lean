import P.SiegelModularVarieties.LieNormalizers.TU
import P.SiegelModularVarieties.LieNormalizers.Term

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex SiegelModularVarieties

variable {g : ℕ}

def coeffEqConstantCoeff (y : idealMvPowerSeries_2 g → ℝ) : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
def coeffIdentity_3 (y : idealMvPowerSeries_2 g → ℝ) : Fin g → ℂ := fun j => (y (.inr j) : ℂ)
def ofRealEqOne (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)
def finSumFinEquivInProof (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) : Fin g → ℂ := coeffEqConstantCoeff y - τ *ᵥ coeffIdentity_3 y
def coeffIdentityWittVector (τ : Pt g) (x : idealMvPowerSeries_2 g → ℝ) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((ofRealEqOne n - coeffIdentity_3 x) ⬝ᵥ τ *ᵥ (ofRealEqOne n - coeffIdentity_3 x) / 2 + (ofRealEqOne n - coeffIdentity_3 x) ⬝ᵥ (coeffEqConstantCoeff x + z) + coeffIdentity_3 x ⬝ᵥ coeffEqConstantCoeff x / 2)
def wittVector_6 (τ : Pt g) (x : idealMvPowerSeries_2 g → ℝ) (z : Fin g → ℂ) : ℂ := ∑' n, coeffIdentityWittVector τ x z n

theorem addEqMul (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, mul_add, exp_add]; rfl
theorem valueNeZero (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem mulEqPow (n : ℤ) : ex n = 1 := by rw [ex, exp_eq_one_iff]; exact ⟨n, by ring⟩
theorem oneIdentity : ex 0 = 1 := by simp [ex]
theorem expIdentity_10 (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by simp [ex, norm_exp]
theorem normEqOne_4 (a : ℝ) : ‖ex a‖ = 1 := by simp [expIdentity_10]

theorem addIdentity_805 (x y : idealMvPowerSeries_2 g → ℝ) : coeffEqConstantCoeff (x + y) = coeffEqConstantCoeff x + coeffEqConstantCoeff y := funext fun j => by simp [coeffEqConstantCoeff]
theorem coeffIdentityIdentity_2 (x y : idealMvPowerSeries_2 g → ℝ) : coeffIdentity_3 (x + y) = coeffIdentity_3 x + coeffIdentity_3 y := funext fun j => by simp [coeffIdentity_3]
theorem coeffIdentityAddIdentityEq (t : ℝ) (y : idealMvPowerSeries_2 g → ℝ) : coeffEqConstantCoeff (t • y) = (t : ℂ) • coeffEqConstantCoeff y := funext fun j => by simp [coeffEqConstantCoeff]
theorem coeffIdentityIdentity (t : ℝ) (y : idealMvPowerSeries_2 g → ℝ) : coeffIdentity_3 (t • y) = (t : ℂ) • coeffIdentity_3 y := funext fun j => by simp [coeffIdentity_3]
theorem addIdentity_343 (τ : Pt g) (x y : idealMvPowerSeries_2 g → ℝ) : finSumFinEquivInProof τ (x + y) = finSumFinEquivInProof τ x + finSumFinEquivInProof τ y := by
  rw [finSumFinEquivInProof, finSumFinEquivInProof, finSumFinEquivInProof, addIdentity_805, coeffIdentityIdentity_2, mulVec_add]; abel
theorem mulVecSmulSmulSubEq (τ : Pt g) (t : ℝ) (y : idealMvPowerSeries_2 g → ℝ) : finSumFinEquivInProof τ (t • y) = (t : ℂ) • finSumFinEquivInProof τ y := by
  rw [finSumFinEquivInProof, finSumFinEquivInProof, coeffIdentityAddIdentityEq, coeffIdentityIdentity, mulVec_smul, smul_sub]

theorem subringIdentityEqInr (x y : idealMvPowerSeries_2 g → ℝ) : ((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) = -(coeffEqConstantCoeff x ⬝ᵥ coeffIdentity_3 y) + coeffIdentity_3 x ⬝ᵥ coeffEqConstantCoeff y := by
  simp [J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, coeffEqConstantCoeff, coeffIdentity_3]

theorem intermediateFieldIdentity_9 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) : intermediateFieldInProof_9 τ y = wittVector_6 τ y 0 := by
  refine tsum_congr fun n => ?_
  show ex ((ofRealEqOne n + -coeffIdentity_3 y) ⬝ᵥ τ *ᵥ (ofRealEqOne n + -coeffIdentity_3 y) / 2 + (ofRealEqOne n + -coeffIdentity_3 y) ⬝ᵥ coeffEqConstantCoeff y - (-coeffIdentity_3 y) ⬝ᵥ coeffEqConstantCoeff y / 2) = _
  rw [coeffIdentityWittVector, ← sub_eq_add_neg, add_zero, neg_dotProduct]
  congr 1; ring

theorem intermediateFieldIdentity_14 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) : intermediateFieldInProof_9 τ y = ThetaGaloisAction.intermediateFieldInProof_2 τ fun i => (y i : ℂ) := by
  rw [intermediateFieldIdentity_9]
  refine tsum_congr fun n => ?_
  rw [coeffIdentityWittVector, add_zero]; rfl

theorem iioIdentity {τ : Pt g} (hτ : τ.IsSymm) (x y : idealMvPowerSeries_2 g → ℝ) :
    valuationStrictBound_2 τ x y = ex (-(coeffIdentity_3 y ⬝ᵥ finSumFinEquivInProof τ y) / 2) * wittVector_6 τ x (finSumFinEquivInProof τ y) := by
  rw [valuationStrictBound_2, intermediateFieldIdentity_9, wittVector_6, wittVector_6, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [coeffIdentityWittVector, coeffIdentityWittVector, ← addEqMul, ← addEqMul, subringIdentityEqInr, addIdentity_805, coeffIdentityIdentity_2, finSumFinEquivInProof, ← sub_sub]
  generalize ofRealEqOne n - coeffIdentity_3 x = u
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub, add_zero]
  linear_combination (1 / 2 : ℂ) * ThetaGaloisAction.dotProductMulVecMulVecTransposeEq_5 hτ u (coeffIdentity_3 y) + (1 / 2 : ℂ) * dotProduct_comm (coeffEqConstantCoeff x) (coeffIdentity_3 y)

theorem normEqIntermediateField_3 (τ : Pt g) (x y : idealMvPowerSeries_2 g → ℝ) : ‖valuationStrictBound_2 τ x y‖ = ‖intermediateFieldInProof_9 τ (x + y)‖ := by
  rw [valuationStrictBound_2, norm_mul, expIdentity_10]; simp

theorem inrIdentity_26 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) : (fun j => (finSumFinEquivInProof τ y j).im) = -(τ.map im *ᵥ fun j => y (.inr j)) := by
  ext j; simp [finSumFinEquivInProof, coeffEqConstantCoeff, coeffIdentity_3, mulVec, dotProduct, im_sum]

theorem inlIdentity_67 (τ : Pt g) (y : idealMvPowerSeries_2 g → ℝ) :
    (fun j => (finSumFinEquivInProof τ y j).re) = (fun j => y (.inl j)) - τ.map re *ᵥ fun j => y (.inr j) := by
  ext j; simp [finSumFinEquivInProof, coeffEqConstantCoeff, coeffIdentity_3, mulVec, dotProduct, re_sum]

theorem yEqZero_14 {τ : Pt g} (hτ : τ ∈ pNeEval g) {y : idealMvPowerSeries_2 g → ℝ} (h : finSumFinEquivInProof τ y = 0) : y = 0 := by
  have h1 := inrIdentity_26 τ y
  have h2 := inlIdentity_67 τ y
  rw [h] at h1 h2
  have h3 : (fun j => y (.inr j)) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hτ.2.det_pos.ne' (neg_eq_zero.1 (h1.symm.trans (funext fun _ => rfl)))
  rw [h3, mulVec_zero, sub_zero] at h2
  ext (j | j)
  exacts [(congrFun h2 j).symm, congrFun h3 j]

theorem xEqY_37 {τ : Pt g} (hτ : τ ∈ pNeEval g) {y y' : idealMvPowerSeries_2 g → ℝ} (h : finSumFinEquivInProof τ y = finSumFinEquivInProof τ y') : y = y' := by
  refine sub_eq_zero.1 (yEqZero_14 hτ ?_)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y', addIdentity_343, mulVecSmulSmulSubEq, h]; simp

theorem zIdentity_36 {τ : Pt g} (hτ : τ ∈ pNeEval g) (z : Fin g → ℂ) : ∃ y, finSumFinEquivInProof τ y = z := by
  let w : Fin g → ℝ := -((τ.map im)⁻¹ *ᵥ fun j => (z j).im)
  refine ⟨Sum.elim ((fun j => (z j).re) + τ.map re *ᵥ w) w, funext fun j => Complex.ext ?_ ?_⟩
  · exact (congrFun (inlIdentity_67 τ _) j).trans (add_sub_cancel_right _ _)
  · refine (congrFun (inrIdentity_26 τ _) j).trans ?_
    show (-(τ.map im *ᵥ w)) j = _
    rw [mulVec_neg, neg_neg, mulVec_mulVec, mul_nonsing_inv _ hτ.2.det_pos.ne'.isUnit, one_mulVec]

end OptimalSubvarieties.B
