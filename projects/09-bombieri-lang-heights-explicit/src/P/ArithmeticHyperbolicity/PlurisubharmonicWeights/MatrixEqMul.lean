import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.SubmatrixDet

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.VecMulVecStarTheory

namespace Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.ConjTransposeVecMulVecPairingTheory

open Arithmetic.Hyperbolic

private lemma starEqOne {a : ℂ} (ha : ‖a‖ = 1) : star a * a = 1 := by
  have h := Complex.conj_mul' a
  rw [ha] at h
  simpa using h

private lemma starEqOne_2 {a : ℂ} (ha : ‖a‖ = 1) : a * star a = 1 := by
  rw [mul_comm]; exact starEqOne ha

theorem distBoundIdentity {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (a : ℂ) (V : Space N) :
    distBound_4 H (a • V) = ‖a‖ ^ 2 * distBound_4 H V := by
  unfold distBound_4
  rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul]
  have h : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star a = (starRingEnd ℂ) a from rfl, Complex.mul_conj']; push_cast; ring
  rw [smul_eq_mul, h, Complex.re_ofReal_mul]

theorem matrixIdentity_291 {N R : ℕ} (s : Fin R → Space N) (c : Matrix (Fin R) (Fin R) ℂ) {a : ℂ} (ha : ‖a‖ = 1) :
    matrixInProof_205 (fun i => a • s i) c = matrixInProof_205 s c := by
  unfold matrixInProof_205
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ext l m
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  have h := starEqOne_2 ha
  calc a * s k l * (star a * star (s i m)) = (a * star a) * (s k l * star (s i m)) := by ring
    _ = s k l * star (s i m) := by rw [h, one_mul]

theorem matrixIdentity_344 {N : ℕ} (y : Space N) {a : ℂ} (ha : ‖a‖ = 1) : matrixInProof_218 (a • y) = matrixInProof_218 y := by
  unfold matrixInProof_218
  congr 1
  ext l m
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
  have h := starEqOne_2 ha
  calc a * y l * (star a * star (y m)) = (a * star a) * (y l * star (y m)) := by ring
    _ = y l * star (y m) := by rw [h, one_mul]

theorem mvPolynomialIdentity_5 {N e : ℕ} {p : MvPolynomial (Fin N) ℂ} (hp : p.IsHomogeneous e) (a : ℂ)
    (y : Space N) : MvPolynomial.eval (a • y) p = a ^ e * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support hd).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

section Pairing

variable {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)

private lemma starIdentity_69 (V W : Space N) :
    star (V + W) ⬝ᵥ H *ᵥ (V + W) =
      star V ⬝ᵥ H *ᵥ V + star V ⬝ᵥ H *ᵥ W + star W ⬝ᵥ H *ᵥ V + star W ⬝ᵥ H *ᵥ W := by
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring

private lemma starIdentity_49 (a : ℂ) (V W : Space N) :
    star (a • V) ⬝ᵥ H *ᵥ W = star a * (star V ⬝ᵥ H *ᵥ W) := by
  rw [star_smul, smul_dotProduct, smul_eq_mul]

private lemma starIdentity_43 (a : ℂ) (V W : Space N) :
    star V ⬝ᵥ H *ᵥ (a • W) = a * (star V ⬝ᵥ H *ᵥ W) := by
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma starIdentity_52 {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (V W : Space N) :
    star W ⬝ᵥ H *ᵥ V = star (star V ⬝ᵥ H *ᵥ W) := by
  simp only [dotProduct, mulVec, star_sum, star_mul', star_star, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : star (H i j) = H j i := by
    have := congrFun (congrFun hH j) i
    rw [conjTranspose_apply] at this
    exact this
  rw [← h]; ring

private lemma starEqZero_2 {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) (V : Space N) :
    (star V ⬝ᵥ H *ᵥ V).im = 0 := by
  have h := starIdentity_52 hH V V
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

private lemma starEqZero_3 {H : Matrix (Fin N) (Fin N) ℂ} (hQ : ∀ V : Space N, star V ⬝ᵥ H *ᵥ V = 0)
    (V W : Space N) : star V ⬝ᵥ H *ᵥ W = 0 := by
  have h1 := starIdentity_69 H V W
  have h2 := starIdentity_69 H V (I • W)
  rw [hQ, hQ, hQ] at h1
  rw [hQ, hQ, hQ, starIdentity_49, starIdentity_43] at h2
  have hs : star I = -I := by simp
  rw [hs] at h2
  have key : (2 * I) * (star V ⬝ᵥ H *ᵥ W) = 0 := by linear_combination (-I) * h1 - h2
  rcases mul_eq_zero.1 key with h | h
  · exfalso; simp at h
  · exact h

private lemma starIdentity_53 (i j : Fin N) :
    H i j = star (Pi.single i (1 : ℂ) : Space N) ⬝ᵥ H *ᵥ (Pi.single j 1 : Space N) := by
  rw [mulVec_single]
  simp [dotProduct, Pi.single_apply]

end Pairing

theorem isHermitianSpaceEq {N : ℕ} {H₁ H₂ : Matrix (Fin N) (Fin N) ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (h : ∀ V, distBound_4 H₁ V = distBound_4 H₂ V) : H₁ = H₂ := by
  have hD : (H₁ - H₂).IsHermitian := h₁.sub h₂
  have hQ : ∀ V : Space N, star V ⬝ᵥ (H₁ - H₂) *ᵥ V = 0 := by
    intro V
    apply Complex.ext
    · have := h V
      unfold distBound_4 at this
      rw [sub_mulVec, dotProduct_sub, Complex.sub_re, this, sub_self, Complex.zero_re]
    · rw [starEqZero_2 hD, Complex.zero_im]
  rw [← sub_eq_zero]
  ext i j
  rw [starIdentity_53 (H₁ - H₂) i j, starEqZero_3 hQ, Matrix.zero_apply]

theorem valueEqZero_269 {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ} {y : Space N}
    (hH : H.IsHermitian) (h : ∀ (V : Space N) (a : ℂ), distBound_4 H (V + a • y) = distBound_4 H V) : H *ᵥ y = 0 := by
  have hy : distBound_4 H y = 0 := by
    have := h 0 1
    rw [zero_add, one_smul] at this
    rw [this]; simp [distBound_4]
  have key : ∀ (V : Space N) (a : ℂ), (a * (star V ⬝ᵥ H *ᵥ y)).re = 0 := by
    intro V a
    have e := h V a
    unfold distBound_4 at e hy
    rw [starIdentity_69, starIdentity_49, starIdentity_43, starIdentity_49, starIdentity_43,
      starIdentity_52 hH V y] at e
    simp only [Complex.add_re] at e
    have hreImpl : (star a * (a * (star y ⬝ᵥ H *ᵥ y))).re = 0 := by
      rw [← mul_assoc, show star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) by
        rw [show star a = (starRingEnd ℂ) a from rfl, Complex.conj_mul']; push_cast; ring,
        Complex.re_ofReal_mul, hy, mul_zero]
    have hc : (star a * star (star V ⬝ᵥ H *ᵥ y)).re = (a * (star V ⬝ᵥ H *ᵥ y)).re := by
      rw [← star_mul', Complex.star_def, Complex.conj_re]
    linarith
  have hw : ∀ V : Space N, star V ⬝ᵥ H *ᵥ y = 0 := by
    intro V
    have h1 := key V 1
    have h2 := key V I
    rw [one_mul] at h1
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h2
    exact Complex.ext (by rw [Complex.zero_re]; exact h1) (by rw [Complex.zero_im]; linarith)
  ext i
  have := hw (Pi.single i 1)
  simpa [dotProduct, Pi.single_apply] using this

private lemma starEqDetIdentity {N : ℕ} (y : Space N) : star y ⬝ᵥ y = ((detIdentity y : ℝ) : ℂ) := by
  simp only [dotProduct, detIdentity, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show star (y i) = (starRingEnd ℂ) (y i) from rfl, Complex.conj_mul']

private lemma matrixEqZero_146 {N : ℕ} {y : Space N} (hy : detIdentity y = 1) : matrixInProof_218 y *ᵥ y = 0 := by
  unfold matrixInProof_218
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, starEqDetIdentity, hy]
  ext l
  simp

private lemma matrixIdentity_1062 {N : ℕ} (y : Space N) : (matrixInProof_218 y)ᴴ = matrixInProof_218 y := by
  unfold matrixInProof_218
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]

private lemma matrixIdentity_1268 {N R : ℕ} (s : Fin R → Space N) (c : Matrix (Fin R) (Fin R) ℂ) :
    matrixInProof_205 s c = Matrix.of (fun l k => s k l) * cᵀ * (Matrix.of (fun l k => s k l))ᴴ := by
  ext l m
  simp only [matrixInProof_205, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    mul_apply, of_apply, transpose_apply, conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem matrixEqMul_35 {N n R : ℕ} {y : Space N} {s : Fin R → Space N} {V : Fin n → Space N}
    (hy : detIdentity y = 1) (hs : ∀ i, s i ∈ Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space N))) :
    ∃ U : Matrix (Fin N) (Fin n) ℂ, ∃ M : Matrix (Fin R) (Fin n) ℂ, ∀ c : Matrix (Fin R) (Fin R) ℂ,
      matrixInProof_218 y * matrixInProof_205 s c * matrixInProof_218 y = U * (Mᴴ * cᵀ * M) * Uᴴ := by
  choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hs i)
  set P := matrixInProof_218 y with hPdef
  have hPs : ∀ k, P *ᵥ s k = ∑ a, g k a.succ • P *ᵥ V a := by
    intro k
    rw [← hg k, mulVec_sum, Fin.sum_univ_succ]
    simp only [mulVec_smul, Fin.cons_zero, Fin.cons_succ]
    rw [hPdef, matrixEqZero_146 hy, smul_zero, zero_add]
  refine ⟨Matrix.of fun l a => (P *ᵥ V a) l, Matrix.of fun i a => star (g i a.succ), fun c => ?_⟩
  set S : Matrix (Fin N) (Fin R) ℂ := Matrix.of fun l k => s k l
  set U : Matrix (Fin N) (Fin n) ℂ := Matrix.of fun l a => (P *ᵥ V a) l
  set M : Matrix (Fin R) (Fin n) ℂ := Matrix.of fun i a => star (g i a.succ)
  have errInProof_14 : P * S = U * Mᴴ := by
    ext l k
    have := congrFun (hPs k) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [mul_apply, S, U, M, of_apply, conjTranspose_apply, star_star]
    rw [show (∑ m, P l m * s k m) = (P *ᵥ s k) l from rfl, this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hSP : Sᴴ * P = M * Uᴴ := by
    have := congrArg conjTranspose errInProof_14
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hPdef, matrixIdentity_1062,
      ← hPdef] at this
  rw [matrixIdentity_1268]
  calc P * (S * cᵀ * Sᴴ) * P = (P * S) * cᵀ * (Sᴴ * P) := by simp only [Matrix.mul_assoc]
    _ = U * (Mᴴ * cᵀ * M) * Uᴴ := by rw [errInProof_14, hSP]; simp only [Matrix.mul_assoc]

end Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.ConjTransposeVecMulVecPairingTheory
