import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.SubmatrixDet

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.VecMulVecStarTheory

namespace Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.MatrixVecMulVecMatrixSubmatrixTheory

open Arithmetic.Hyperbolic

private theorem starLeDetIdentity_2 {R : ℕ} (D : Matrix (Fin R) (Fin R) ℂ) (x : Space R) :
    ‖star x ⬝ᵥ D *ᵥ x‖ ≤ (∑ i, ∑ k, ‖D i k‖) * detIdentity x := by
  have hx : ∀ i, ‖x i‖ ^ 2 ≤ detIdentity x := fun i => by
    unfold detIdentity
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  have htermImpl : ∀ i k, ‖star (x i) * (D i k * x k)‖ ≤ ‖D i k‖ * detIdentity x := fun i k => by
    rw [norm_mul, norm_mul, norm_star]
    have h1 : ‖x i‖ * ‖x k‖ ≤ detIdentity x := by
      nlinarith [hx i, hx k, sq_nonneg (‖x i‖ - ‖x k‖), norm_nonneg (x i), norm_nonneg (x k)]
    nlinarith [norm_nonneg (D i k)]
  simp only [dotProduct, mulVec, Pi.star_apply]
  calc ‖∑ i, star (x i) * ∑ k, D i k * x k‖ ≤ ∑ i, ‖star (x i) * ∑ k, D i k * x k‖ := norm_sum_le _ _
    _ = ∑ i, ‖∑ k, star (x i) * (D i k * x k)‖ := by simp only [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, ‖star (x i) * (D i k * x k)‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i, ∑ k, ‖D i k‖ * detIdentity x := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => htermImpl i k
    _ = (∑ i, ∑ k, ‖D i k‖) * detIdentity x := by rw [Finset.sum_mul]; simp only [Finset.sum_mul]

theorem spaceLeStar {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} {m : ℝ} (hm : 0 < m)
    (hc : ∀ x : Space R, m * detIdentity x ≤ (star x ⬝ᵥ c *ᵥ x).re) :
    ∀ᶠ c' in 𝓝 c, ∀ x : Space R, m / 2 * detIdentity x ≤ (star x ⬝ᵥ c' *ᵥ x).re := by
  set ε : ℝ := m / (2 * ((R : ℝ) ^ 2 + 1)) with hε
  have hDivPosIdentity_2 : 0 < ε := by positivity
  have hentry : ∀ i k, ∀ᶠ c' in 𝓝 c, ‖(c' : Matrix (Fin R) (Fin R) ℂ) i k - c i k‖ < ε := fun i k => by
    have hcont : Continuous fun c' : Matrix (Fin R) (Fin R) ℂ => c' i k := continuous_id.matrix_elem i k
    have := hcont.tendsto c
    exact (Metric.tendsto_nhds.1 this) ε hDivPosIdentity_2 |>.mono fun c' h => by rwa [dist_eq_norm] at h
  have hallImpl : ∀ᶠ c' in 𝓝 c, ∀ i k, ‖(c' : Matrix (Fin R) (Fin R) ℂ) i k - c i k‖ < ε :=
    eventually_all.2 fun i => eventually_all.2 fun k => hentry i k
  filter_upwards [hallImpl] with c' hc' x
  have hsum : (∑ i, ∑ k, ‖(c' - c) i k‖) ≤ m / 2 := by
    calc (∑ i, ∑ k, ‖(c' - c) i k‖) ≤ ∑ _i : Fin R, ∑ _k : Fin R, ε :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => (hc' i k).le
      _ = (R : ℝ) ^ 2 * ε := by simp [Finset.sum_const, Finset.card_univ]; ring
      _ ≤ m / 2 := by
          rw [hε]
          have hR : (0 : ℝ) ≤ (R : ℝ) ^ 2 := by positivity
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hdiff := starLeDetIdentity_2 (c' - c) x
  have hsplit : star x ⬝ᵥ c' *ᵥ x = star x ⬝ᵥ c *ᵥ x + star x ⬝ᵥ (c' - c) *ᵥ x := by
    rw [sub_mulVec, dotProduct_sub]; ring
  have hreImpl : -(‖star x ⬝ᵥ (c' - c) *ᵥ x‖) ≤ (star x ⬝ᵥ (c' - c) *ᵥ x).re := by
    have := Complex.abs_re_le_norm (star x ⬝ᵥ (c' - c) *ᵥ x)
    linarith [neg_abs_le (star x ⬝ᵥ (c' - c) *ᵥ x).re]
  have hContDiffEqContDiffId : 0 ≤ detIdentity x := Finset.sum_nonneg fun i _ => by positivity
  rw [hsplit, Complex.add_re]
  have := hc x
  nlinarith

private theorem starEqZero_4 {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (x : Space R) :
    (star x ⬝ᵥ c *ᵥ x).im = 0 := by
  have h : star (star x ⬝ᵥ c *ᵥ x) = star x ⬝ᵥ c *ᵥ x := by
    conv_lhs => rw [star_dotProduct, star_mulVec, star_star, ← dotProduct_mulVec, hc.eq]
  have := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at this
  linarith

theorem posDefInProof_8 {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) {m : ℝ} (hm : 0 < m)
    (h : ∀ x : Space R, m * detIdentity x ≤ (star x ⬝ᵥ c *ᵥ x).re) : c.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hc fun x hx => ?_
  have hpos : 0 < detIdentity x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    unfold detIdentity
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2) (Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  exact Complex.pos_iff.2 ⟨lt_of_lt_of_le (by positivity) (h x), (starEqZero_4 hc x).symm⟩

theorem continuousSubmatrixDet {N n : ℕ} : Continuous (submatrixDet_2 (N := N) n) := by
  unfold submatrixDet_2
  refine Continuous.div_const (continuous_finsetSum _ fun α _ => ?_) _
  exact Complex.continuous_re.comp (continuous_id.matrix_submatrix α α).matrix_det

theorem spaceGtMatrix {N R : ℕ} : Continuous fun p : (Fin R → Space N) × Matrix (Fin R) (Fin R) ℂ =>
    matrixInProof_205 p.1 p.2 := by
  unfold matrixInProof_205
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
  refine Continuous.smul (continuous_snd.matrix_elem i k) ?_
  exact Continuous.matrix_vecMulVec ((continuous_apply k).comp continuous_fst)
    ((continuous_apply i).comp continuous_fst).star

theorem continuousMatrix_2 {N : ℕ} : Continuous (matrixInProof_218 (N := N)) := by
  unfold matrixInProof_218
  exact continuous_const.sub (Continuous.matrix_vecMulVec continuous_id continuous_id.star)

end Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.MatrixVecMulVecMatrixSubmatrixTheory
