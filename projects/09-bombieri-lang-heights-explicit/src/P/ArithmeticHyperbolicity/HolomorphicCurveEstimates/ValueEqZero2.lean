import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.StarDotProductMulVecCommStarDotTheory

theorem distBoundIdentity {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (a : ℂ) (V : Space k) :
    distBound_4 H (a • V) = ‖a‖ ^ 2 * distBound_4 H V := by
  simp only [distBound_4, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem distBoundIdentity_15 {k : ℕ} (c : Fin k → Fin k → ℂ) (V : Space k) :
    distBound_4 (Matrix.of fun i j => (c i j + star (c j i)) / 2) V = distBound_4 (Matrix.of c) V := by
  have key : ∀ i j, (star (V i) * ((c i j + star (c j i)) / 2 * V j)).re
      = ((star (V i) * (c i j * V j)).re + (star (V j) * (c j i * V i)).re) / 2 := by
    intro i j
    have h2 : (star (V i) * (star (c j i) * V j)).re = (star (V j) * (c j i * V i)).re := by
      rw [← Complex.conj_re]; congr 1; simp; ring
    rw [← h2, show star (V i) * ((c i j + star (c j i)) / 2 * V j)
      = (star (V i) * (c i j * V j) + star (V i) * (star (c j i) * V j)) / 2 by ring]
    simp [Complex.div_ofNat_re]
  simp only [distBound_4, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Complex.re_sum, Pi.star_apply, key]
  simp only [add_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (star (V j) * (c j i * V i)).re / 2)]
  simp only [← Finset.sum_add_distrib]
  congr 1; ext i; congr 1; ext j; ring

theorem distBoundPos {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) {V : Space k} (hV : V ≠ 0) :
    0 < distBound_4 H V :=
  (Complex.pos_iff.mp (hH.dotProduct_mulVec_pos hV)).1

private theorem starEqDistBound {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : Space k) :
    star V ⬝ᵥ H *ᵥ V = (distBound_4 H V : ℂ) := by
  have h := hH.star_dotProduct_mulVec_comm V V
  apply Complex.ext
  · simp [distBound_4]
  · have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

theorem starIdentity_16 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.IsHermitian) (V : Space k) :
    star (H *ᵥ V) ⬝ᵥ V = (distBound_4 H V : ℂ) := by
  rw [star_mulVec, hH.eq, ← dotProduct_mulVec, starEqDistBound hH]

theorem distBoundIdentity_13 {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (V : Space k) :
    distBound_4 H⁻¹ (H *ᵥ V) = distBound_4 H V := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have : H⁻¹ *ᵥ (H *ᵥ V) = V := by rw [mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  unfold distBound_4
  rw [this, starIdentity_16 hH.isHermitian, Complex.ofReal_re]
  rfl

theorem starLeMul {k : ℕ} {H : Matrix (Fin k) (Fin k) ℂ} (hH : H.PosDef) (l V : Space k) :
    ‖star l ⬝ᵥ V‖ ^ 2 ≤ distBound_4 H V * distBound_4 H⁻¹ l := by
  have hu : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hIsIntegralIdentity_7 : H⁻¹.IsHermitian := hH.isHermitian.inv
  set μ := H⁻¹ *ᵥ l
  have h1 : star μ ⬝ᵥ H *ᵥ V = star l ⬝ᵥ V := by
    rw [star_mulVec, hIsIntegralIdentity_7.eq, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul H hu, one_mulVec]
  have h2 : distBound_4 H μ = distBound_4 H⁻¹ l := by
    have : H *ᵥ μ = l := by rw [mulVec_mulVec, mul_nonsing_inv H hu, one_mulVec]
    unfold distBound_4; rw [this, star_mulVec, hIsIntegralIdentity_7.eq, ← dotProduct_mulVec]
  have cs := hH.star_dotProduct_mulVec_mul_le μ V
  rw [h1, starEqDistBound hH.isHermitian, starEqDistBound hH.isHermitian, h2, Complex.star_def,
    Complex.conj_mul'] at cs
  have := (Complex.le_def.mp cs).1
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at this
  linarith

private theorem detIdentityEqStar_3 {N : ℕ} (w : Space N) : (detIdentity w : ℂ) = star w ⬝ᵥ w := by
  simp only [detIdentity, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast; rfl

private theorem detIdentityIdentity_38 {N : ℕ} (a : ℂ) (w : Space N) : detIdentity (a • w) = ‖a‖ ^ 2 * detIdentity w := by
  simp only [detIdentity, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem detIdentityIdentity_7 {N : ℕ} {x : Space N} (hx : x ≠ 0) (V : Space N) (a : ℂ) :
    detIdentity (a • (V - ((star x ⬝ᵥ V) / (detIdentity x : ℂ)) • x)) = detIdentity (a • x) * measurableEqCons x V := by
  have hnx : 0 < detIdentity x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2) (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
      (fun i _ => by positivity) (Finset.mem_univ i))
  rw [detIdentityIdentity_38, detIdentityIdentity_38, measurableEqCons]
  have hsub : detIdentity (V - ((star x ⬝ᵥ V) / (detIdentity x : ℂ)) • x) = detIdentity V - ‖star x ⬝ᵥ V‖ ^ 2 / detIdentity x := by
    apply Complex.ofReal_injective
    have hpV : star V ⬝ᵥ x = star (star x ⬝ᵥ V) := by
      rw [star_dotProduct]
    have hn : (detIdentity x : ℂ) ≠ 0 := by exact_mod_cast hnx.ne'
    rw [detIdentityEqStar_3]
    simp only [star_sub, star_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, hpV, ← detIdentityEqStar_3]
    push_cast
    rw [← Complex.conj_mul', star_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    ring
  rw [hsub]
  field_simp

theorem valueEqZero_767 (y V : Space 1) : measurableEqCons y V = 0 := by
  simp [measurableEqCons, detIdentity, dotProduct, mul_pow]

end Arithmetic.Hyperbolic.StarDotProductMulVecCommStarDotTheory
