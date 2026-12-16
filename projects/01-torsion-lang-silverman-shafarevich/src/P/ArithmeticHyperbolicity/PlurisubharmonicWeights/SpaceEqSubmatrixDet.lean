import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.SubmatrixDet

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.VecMulVecStarTheory

namespace Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.ConjTransposeVecMulVecTraceVecMulTheory

open Arithmetic.Hyperbolic

variable {N R n : ℕ}

private theorem starEqDetIdentity (v : Space N) : star v ⬝ᵥ v = (detIdentity v : ℂ) := by
  simp only [dotProduct, detIdentity, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private theorem starIdentity_29 (s : Fin R → Space N) (c : Matrix (Fin R) (Fin R) ℂ) (η : Space N) :
    star η ⬝ᵥ matrixInProof_205 s c *ᵥ η = star (fun i => star η ⬝ᵥ s i) ⬝ᵥ c *ᵥ fun i => star η ⬝ᵥ s i := by
  simp only [matrixInProof_205, sum_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sum, dotProduct_smul]
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h : (∑ x, η x * star (s i x)) = ∑ x, star (s i x) * η x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  ring

private theorem detIdentityEqStar (w : Space n) : detIdentity w = (star w ⬝ᵥ w).re := by
  rw [starEqDetIdentity, Complex.ofReal_re]

private theorem distBoundEqDetIdentity_2 (w : Space n) : distBound_4 (1 : Matrix (Fin n) (Fin n) ℂ) w = detIdentity w := by
  rw [distBound_4, one_mulVec, detIdentityEqStar]

private theorem matrixIsHermitian (s : Fin R → Space N) {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) :
    (matrixInProof_205 s c).IsHermitian := by
  unfold matrixInProof_205 IsHermitian
  rw [conjTranspose_sum]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_vecMulVec, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← hc.apply i k]

private theorem matrixIsHermitian_2 (y : Space N) : (matrixInProof_218 y).IsHermitian := by
  unfold matrixInProof_218 IsHermitian
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

private theorem starIdentity_16 {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian) (u v : Space N) :
    star v ⬝ᵥ E *ᵥ u = star (star u ⬝ᵥ E *ᵥ v) := by
  rw [star_dotProduct, star_mulVec, hE.eq, dotProduct_mulVec]

private theorem eEqZero_3 {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian)
    (h : ∀ v : Space N, (star v ⬝ᵥ E *ᵥ v).re = 0) : E = 0 := by
  have hreImpl : ∀ u v : Space N, (star u ⬝ᵥ E *ᵥ v).re = 0 := by
    intro u v
    have h1 := h (u + v)
    simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add, Complex.add_re, h u, h v] at h1
    rw [starIdentity_16 hE u v, Complex.star_def, Complex.conj_re] at h1
    linarith
  have hallImpl : ∀ u v : Space N, star u ⬝ᵥ E *ᵥ v = 0 := by
    intro u v
    have h2 := hreImpl u (Complex.I • v)
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at h2
    refine Complex.ext (hreImpl u v) ?_
    simpa using h2
  ext i j
  have h3 := hallImpl (Pi.single i 1) (Pi.single j 1)
  simpa using h3

private theorem starEqZero {y : Space N} (hy : detIdentity y = 1) (v : Space N) :
    star y ⬝ᵥ matrixInProof_218 y *ᵥ v = 0 := by
  rw [matrixInProof_218, sub_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
    starEqDetIdentity, hy]
  simp

private theorem starIdentity_23 (y : Space N) (D : Matrix (Fin N) (Fin N) ℂ) (v : Space N) :
    star v ⬝ᵥ (matrixInProof_218 y * D * matrixInProof_218 y) *ᵥ v = star (matrixInProof_218 y *ᵥ v) ⬝ᵥ D *ᵥ (matrixInProof_218 y *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, (matrixIsHermitian_2 y).eq]

private theorem matrixEqZero_97 {c : Matrix (Fin R) (Fin R) ℂ} {y : Space N} {s : Fin R → Space N}
    {b : Fin n → Space N} (hy : detIdentity y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : Space N, ξ ⬝ᵥ y = 0 → detIdentity (fun j => ξ ⬝ᵥ b j) = distBound_4 c fun i => ξ ⬝ᵥ s i) :
    matrixInProof_218 y * (matrixInProof_205 b 1 - matrixInProof_205 s c) * matrixInProof_218 y = 0 := by
  refine eEqZero_3 ?_ fun v => ?_
  · have hD : (matrixInProof_205 b 1 - matrixInProof_205 s c).IsHermitian :=
      (matrixIsHermitian b isHermitian_one).sub (matrixIsHermitian s hc)
    unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, (matrixIsHermitian_2 y).eq, hD.eq, Matrix.mul_assoc]
  · rw [starIdentity_23]
    set η := matrixInProof_218 y *ᵥ v
    have hη : star η ⬝ᵥ y = 0 := by
      rw [star_dotProduct, starEqZero hy, star_zero]
    have h := hb (star η) hη
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, starIdentity_29, starIdentity_29]
    rw [detIdentityEqStar] at h
    simp only [distBound_4, one_mulVec] at h ⊢
    linarith

private theorem matrixEqVecMulVec (b : Fin n → Space N) :
    matrixInProof_205 b 1 = ∑ j, vecMulVec (b j) (star (b j)) := by
  simp [matrixInProof_205, one_apply, ite_smul]

private theorem matrixEqH_2 {H : Matrix (Fin N) (Fin N) ℂ} {y : Space N} (polynomialEval_20 : H *ᵥ y = 0) :
    H * matrixInProof_218 y = H := by
  rw [matrixInProof_218, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, polynomialEval_20]
  simp

private theorem matrixEqH_3 {H : Matrix (Fin N) (Fin N) ℂ} {y : Space N} (hH : H.IsHermitian)
    (polynomialEval_20 : H *ᵥ y = 0) : matrixInProof_218 y * H = H := by
  have h : star y ᵥ* H = 0 := by
    rw [← hH.eq, ← star_mulVec, polynomialEval_20, star_zero]
  rw [matrixInProof_218, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, h]
  simp

private theorem matrixEqStar_3 (y v : Space N) : matrixInProof_218 y *ᵥ v = v - (star y ⬝ᵥ v) • y := by
  rw [matrixInProof_218, sub_mulVec, one_mulVec, vecMulVec_mulVec]
  simp

theorem distBoundEqMatrix {N R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {c : Matrix (Fin R) (Fin R) ℂ}
    {y : Space N} {s : Fin R → Space N} {b : Fin n → Space N} (hy : detIdentity y = 1) (hH : H.IsHermitian)
    (polynomialEval_20 : H *ᵥ y = 0) (hc : c.IsHermitian)
    (hb : ∀ ξ : Space N, ξ ⬝ᵥ y = 0 → detIdentity (fun j => ξ ⬝ᵥ b j) = distBound_4 c fun i => ξ ⬝ᵥ s i) :
    ∑ j, distBound_4 H (b j) = (H * matrixInProof_205 s c).trace.re := by
  have hsum : ∑ j, distBound_4 H (b j) = (H * matrixInProof_205 b 1).trace.re := by
    rw [matrixEqVecMulVec, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [distBound_4, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hzeroImpl := matrixEqZero_97 hy hc hb
  have htrImpl : (H * (matrixInProof_205 b 1 - matrixInProof_205 s c)).trace = 0 := by
    calc (H * (matrixInProof_205 b 1 - matrixInProof_205 s c)).trace
        = (matrixInProof_218 y * (H * matrixInProof_218 y * (matrixInProof_205 b 1 - matrixInProof_205 s c))).trace := by
          rw [matrixEqH_2 polynomialEval_20, ← Matrix.mul_assoc, matrixEqH_3 hH polynomialEval_20]
      _ = (H * (matrixInProof_218 y * (matrixInProof_205 b 1 - matrixInProof_205 s c) * matrixInProof_218 y)).trace := by
          rw [trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hzeroImpl, Matrix.mul_zero, trace_zero]
  rw [hsum]
  rw [Matrix.mul_sub, trace_sub, sub_eq_zero] at htrImpl
  rw [htrImpl]

private theorem spaceIdentity_9 (hG : DepLamAllDepData) {y : Space N} (hy : detIdentity y = 1) (b : Fin n → Space N) :
    cardEqT (Fin.cons y b : Fin (n + 1) → Space N) = cardEqT (N := N) fun j => matrixInProof_218 y *ᵥ b j := by
  have hyyImpl : star y ⬝ᵥ y = 1 := by rw [starEqDetIdentity, hy, Complex.ofReal_one]
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun a k =>
    if a = k then 1 else if k = 0 then -((Fin.cons 0 fun j => star y ⬝ᵥ b j : Fin (n + 1) → ℂ) a) else 0
  have mulLeAdd : (fun a => ∑ k, M a k • (Fin.cons y b : Fin (n + 1) → Space N) k) =
      Fin.cons y fun j => matrixInProof_218 y *ᵥ b j := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [M]
    · simp [M, Fin.sum_univ_succ, Fin.succ_ne_zero, matrixEqStar_3, Fin.succ_inj, sub_eq_neg_add]
  have hdetImpl : M.det = 1 := by
    have hsub : M.submatrix Fin.succ Fin.succ = 1 := by
      ext a k
      simp [M, one_apply, Fin.succ_inj, Fin.succ_ne_zero]
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero, hsub, det_one]
    simp [M, (Fin.succ_ne_zero _).symm]
  have evalEqNatDegree := ((hG N (n + 1)).1 (Fin.cons y b)).2.2 M
  rw [mulLeAdd, hdetImpl, norm_one, one_pow, one_mul] at evalEqNatDegree
  rw [← evalEqNatDegree, cardEqT, cardEqT, det_succ_row_zero, Fin.sum_univ_succ]
  have hSpanIdentity_2 : ∀ j, star y ⬝ᵥ matrixInProof_218 y *ᵥ b j = 0 := fun j => starEqZero hy _
  simp [hyyImpl, hSpanIdentity_2]
  rfl

private theorem submatrixDetIdentity (hG : DepLamAllDepData) (B : Fin n → Space N) :
    submatrixDet_2 n (matrixInProof_205 B 1) = cardEqT B := by
  set A : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun l j => B j l
  have hA : matrixInProof_205 B 1 = A * Aᴴ := by
    rw [matrixEqVecMulVec]
    ext l m
    simp [A, mul_apply, vecMulVec_apply, Matrix.sum_apply]
  have hMatrixGt : ∀ α : Fin n → Fin N, ((A * Aᴴ).submatrix α α).det.re = ‖adjugateEqPerm B α‖ ^ 2 := by
    intro α
    have hsub : (A * Aᴴ).submatrix α α = A.submatrix α id * (A.submatrix α id)ᴴ := by
      ext a k
      simp [mul_apply]
    have hm : adjugateEqPerm B α = (A.submatrix α id).det := by
      rw [adjugateEqPerm, ← det_transpose]
      rfl
    rw [hsub, det_mul, det_conjTranspose, hm, Complex.star_def, Complex.mul_conj']
    norm_cast
  have hfactImpl := ((hG N n).1 B).1
  rw [submatrixDet_2, hA]
  simp only [hMatrixGt]
  have hContDiffEqContDiffId : (∑ α, ‖adjugateEqPerm B α‖ ^ 2) = detIdentity (adjugateEqPerm B) := rfl
  rw [hContDiffEqContDiffId, ← hfactImpl]
  have hpos : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem spaceEqSubmatrixDet {N R n : ℕ} (hG : DepLamAllDepData) {c : Matrix (Fin R) (Fin R) ℂ}
    {y : Space N} {s : Fin R → Space N} {b : Fin n → Space N} (hy : detIdentity y = 1) (hc : c.IsHermitian)
    (hb : ∀ ξ : Space N, ξ ⬝ᵥ y = 0 → detIdentity (fun j => ξ ⬝ᵥ b j) = distBound_4 c fun i => ξ ⬝ᵥ s i) :
    cardEqT (Fin.cons y b : Fin (n + 1) → Space N) = submatrixDet_2 n (matrixInProof_218 y * matrixInProof_205 s c * matrixInProof_218 y) := by
  have hzeroImpl := matrixEqZero_97 hy hc hb
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero] at hzeroImpl
  have hP : matrixInProof_218 y * matrixInProof_205 b 1 * matrixInProof_218 y = matrixInProof_205 (fun j => matrixInProof_218 y *ᵥ b j) 1 := by
    rw [matrixEqVecMulVec, matrixEqVecMulVec, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hvImpl : star (b j) ᵥ* matrixInProof_218 y = star (matrixInProof_218 y *ᵥ b j) := by
      rw [star_mulVec, (matrixIsHermitian_2 y).eq]
    rw [mul_vecMulVec, vecMulVec_mul, hvImpl]
  rw [← hzeroImpl, hP, submatrixDetIdentity hG, spaceIdentity_9 hG hy]

end Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.ConjTransposeVecMulVecTraceVecMulTheory
