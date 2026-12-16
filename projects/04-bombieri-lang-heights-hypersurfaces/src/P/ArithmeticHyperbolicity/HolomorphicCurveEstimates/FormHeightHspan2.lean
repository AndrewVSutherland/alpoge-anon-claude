import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.SubmatrixDet
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.SpaceEqSubmatrixDet
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ALtDet
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.MvPolynomialMemMatrix
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.MatrixEqMul
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.ContinuousMatrix
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.DistBoundEqMatrix

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder

namespace Arithmetic.Hyperbolic.Log

open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.VecMulVecStarTheory
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.ConjTransposeVecMulVecTraceVecMulTheory
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.PosDefIffEigenvaluesPosGeomMeanLeTheory
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.ExistsContinuousSumOneOfIsOpenIsTheory
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.ConjTransposeVecMulVecPairingTheory
open Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.MatrixVecMulVecMatrixSubmatrixTheory
open Arithmetic.Hyperbolic.Log.MetricBallTheory.CardConditionCondition.QuotKerEquivRangeSymmApplyImageTheory_2

private def comapEqOne {P : ℕ} (u : Space P) : Space P := ((Real.sqrt (detIdentity u))⁻¹ : ℂ) • u

private theorem normIdentity_3 {P : ℕ} (a : ℂ) (u : Space P) : detIdentity (a • u) = ‖a‖ ^ 2 * detIdentity u := by
  unfold detIdentity
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem valuePos_31 {P : ℕ} {u : Space P} (hu : u ≠ 0) : 0 < detIdentity u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  unfold detIdentity
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem detIdentityEqOne {P : ℕ} {u : Space P} (hu : u ≠ 0) : detIdentity (comapEqOne u) = 1 := by
  have hp := valuePos_31 hu
  unfold comapEqOne
  rw [normIdentity_3, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem uEqSqrt {P : ℕ} {u : Space P} (hu : u ≠ 0) :
    u = (Real.sqrt (detIdentity u) : ℂ) • comapEqOne u := by
  have hs : (Real.sqrt (detIdentity u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (valuePos_31 hu)).ne'
  unfold comapEqOne
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem unfoldNormIdentityEq {P : ℕ} (u : Space P) {a : ℂ} (ha : ‖a‖ = 1) :
    comapEqOne (a • u) = a • comapEqOne u := by
  unfold comapEqOne
  rw [normIdentity_3, ha, one_pow, one_mul, smul_comm]

private theorem continuousAtInProof_5 {P : ℕ} {u : Space P} (hu : u ≠ 0) : ContinuousAt comapEqOne u := by
  have hc : Continuous (detIdentity (ι := Fin P)) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2
  have hs : (Real.sqrt (detIdentity u) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (valuePos_31 hu)).ne'
  show ContinuousAt (fun v : Space P => ((Real.sqrt (detIdentity v))⁻¹ : ℂ) • v) u
  exact ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hc)).continuousAt.inv₀ hs).smul
    continuousAt_id

private theorem consSpace_3 {N n : ℕ} (hG : DepLamAllDepData) (a : ℂ) (u : Space N) (V : Fin n → Space N) :
    cardEqT (Fin.cons (a • u) V : Fin (n + 1) → Space N) = ‖a‖ ^ 2 * cardEqT (Fin.cons u V : Fin (n + 1) → Space N) := by
  have h := ((hG N (n + 1)).1 (Fin.cons u V : Fin (n + 1) → Space N)).2.2
    (Matrix.diagonal (Fin.cons a fun _ => 1))
  have hB : (fun i => ∑ j, Matrix.diagonal (Fin.cons a fun _ => (1 : ℂ)) i j •
      (Fin.cons u V : Fin (n + 1) → Space N) j) = (Fin.cons (a • u) V : Fin (n + 1) → Space N) := by
    funext i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.diagonal_apply_ne _ hj.symm, zero_smul]) (by simp),
      Matrix.diagonal_apply_eq]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hB, Matrix.det_diagonal, Fin.prod_univ_succ] at h
  simpa using h


private theorem valueEqMvPolynomial {N R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space N)
    (c : Space R) : sumEqRange σ y c = ∑ i, c i • fun l => MvPolynomial.eval y (σ i l) := by
  funext l
  simp [sumEqRange, Finset.sum_apply]

private def spaceInProof_9 {N n : ℕ} (C : Pair N n) (y : Space N) (i : Fin C.R) : Space N :=
  fun l => MvPolynomial.eval y (C.field i l)

private def spaceInProof_12 {N n : ℕ} (C : Pair N n) (y : Space N) (i : Fin C.R) : Space C.P :=
  fun a => MvPolynomial.eval y (C.value i a)

private def spaceInProof_7 {N n : ℕ} (C : Pair N n) (y : Space N) : Space C.P :=
  fun a => MvPolynomial.eval y (C.euler a)

private def SpaceDetIdentityCondition_2 {N n : ℕ} (C : Pair N n) (H : Space N → Fin N → Fin N → ℂ) (φ : Space N → ℝ)
    (y : Space N) (h : Matrix (Fin C.R) (Fin C.R) ℂ) : Prop :=
  (∃ m > 0, ∀ x : Space C.R, m * detIdentity x ≤ (star x ⬝ᵥ h *ᵥ x).re) ∧
  (Matrix.of (H y) * matrixInProof_205 (spaceInProof_9 C y) h).trace.re < n ∧
  Real.exp (-φ y) / detIdentity (spaceInProof_7 C y) < submatrixDet_2 n
    (matrixInProof_218 (comapEqOne (spaceInProof_7 C y)) * matrixInProof_205 (spaceInProof_12 C y) h * matrixInProof_218 (comapEqOne (spaceInProof_7 C y)))

private theorem matrixIdentity_482 {N R : ℕ} (s : Fin R → Space N) (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) :
    matrixInProof_205 s (c₁ + c₂) = matrixInProof_205 s c₁ + matrixInProof_205 s c₂ := by
  simp only [matrixInProof_205, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem matrixIdentity_480 {N R : ℕ} (s : Fin R → Space N) (t : ℝ) (c : Matrix (Fin R) (Fin R) ℂ) :
    matrixInProof_205 s (t • c) = t • matrixInProof_205 s c := by
  simp only [matrixInProof_205, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

private theorem distBoundEqDetIdentity {k R : ℕ} (S : Matrix (Fin k) (Fin R) ℂ) (w : Space R) :
    distBound_4 (Sᴴ * S) w = detIdentity (S *ᵥ w) := by
  unfold distBound_4 detIdentity
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem isHermitianInProof_2 {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (t : ℝ) :
    (t • c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hc.eq, star_trivial]

private theorem starIdentity_21 {R : ℕ} (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) (x : Space R) :
    (star x ⬝ᵥ (a • c₁ + b • c₂) *ᵥ x).re = a * (star x ⬝ᵥ c₁ *ᵥ x).re + b * (star x ⬝ᵥ c₂ *ᵥ x).re := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private theorem matrixIdentity_487 {N R : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (s : Fin R → Space N)
    (c₁ c₂ : Matrix (Fin R) (Fin R) ℂ) (a b : ℝ) :
    (A * matrixInProof_205 s (a • c₁ + b • c₂)).trace.re = a * (A * matrixInProof_205 s c₁).trace.re + b * (A * matrixInProof_205 s c₂).trace.re := by
  rw [matrixIdentity_482, matrixIdentity_480, matrixIdentity_480, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re,
    smul_eq_mul, smul_eq_mul]

private theorem continuousDetIdentity {P : ℕ} : Continuous (detIdentity (ι := Fin P)) :=
  continuous_finsetSum _ fun i _ => (continuous_norm.comp (continuous_apply i)).pow 2


theorem formHeightHspan : CardConditionCondition := by
  intro fderivInProof_19 hclosedInProof_3 sigmaInProof_5 formHeightImpl N n C δ φ hsup
  obtain ⟨hcpt, -, -⟩ := hclosedInProof_3 N n C.toPair.toCone
  obtain ⟨⟨H, hHc, hH⟩, ⟨b0Impl, hb0Impl⟩, -, -⟩ := formHeightImpl N n C δ φ hsup.1
  set S : Set (Space N) := {y ∈ C.pts | detIdentity y = 1} with hSdef
  have hcf : ∀ y c, sumEqRange C.field y c = ∑ i, c i • spaceInProof_9 C.toPair y i := fun y c => valueEqMvPolynomial _ _ _
  have hcvImpl : ∀ y c, sumEqRange C.value y c = ∑ i, c i • spaceInProof_12 C.toPair y i := fun y c => valueEqMvPolynomial _ _ _
  have hAevalEqAlgebraMap_3 : ∀ y (c : Fin n → Space C.R), C.finrankEqLogHeight y c =
      Fin.cons (spaceInProof_7 C.toPair y) fun j => ∑ i, c j i • spaceInProof_12 C.toPair y i := by
    intro y c
    simp only [Pair.finrankEqLogHeight, hcvImpl]
    rfl
  have polynomialEval_20 : ∀ y ∈ C.pts, Matrix.of (H y) *ᵥ y = 0 := by
    intro y hy
    refine valueEqZero_269 ((hH y hy).1) fun V a => ?_
    have := ((hb0Impl y hy).2 V).2.2 1 a one_ne_zero
    rw [one_smul, one_smul, (hH y hy).2, (hH y hy).2] at this
    exact this
  have hu0 : ∀ y ∈ S, spaceInProof_7 C.toPair y ≠ 0 := by
    rintro y ⟨hy, hy1⟩ hu
    obtain ⟨-, -, hkerImpl, ⟨c, hcyImpl, hcu⟩, -⟩ := C.fibre y hy
    have h0 : sumEqRange C.field y c = 0 := hkerImpl c (hcu.trans hu)
    rw [hcyImpl] at h0
    subst h0
    simp [detIdentity] at hy1
  have hnuImpl : ∀ y ∈ S, 0 < detIdentity (spaceInProof_7 C.toPair y) := fun y hy => valuePos_31 (hu0 y hy)
  have hv1 : ∀ y ∈ S, detIdentity (comapEqOne (spaceInProof_7 C.toPair y)) = 1 := fun y hy => detIdentityEqOne (hu0 y hy)
  have hToPairIdentity : ∀ y ∈ S, ∀ ξ : Space C.P, ξ ⬝ᵥ comapEqOne (spaceInProof_7 C.toPair y) = 0 → ξ ⬝ᵥ spaceInProof_7 C.toPair y = 0 := by
    intro y hy ξ hξ
    rw [uEqSqrt (hu0 y hy), dotProduct_smul, hξ, smul_zero]
  have transvectionInProof_6 : ∀ y ∈ S, ∀ V : Fin n → Space C.P, cardEqT (Fin.cons (spaceInProof_7 C.toPair y) V : Fin (n + 1) → Space C.P) =
      detIdentity (spaceInProof_7 C.toPair y) * cardEqT (Fin.cons (comapEqOne (spaceInProof_7 C.toPair y)) V : Fin (n + 1) → Space C.P) := by
    intro y hy V
    have h := consSpace_3 fderivInProof_19 (Real.sqrt (detIdentity (spaceInProof_7 C.toPair y)) : ℂ) (comapEqOne (spaceInProof_7 C.toPair y)) V
    rw [← uEqSqrt (hu0 y hy), Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hnuImpl y hy).le] at h
    exact h
  have hkerImpl : ∀ y ∈ C.pts, ∀ d : Space C.R, ∑ i, d i • spaceInProof_12 C.toPair y i = 0 →
      ∑ i, d i • spaceInProof_9 C.toPair y i = 0 := by
    intro y hy d hd
    have := (C.fibre y hy).2.2.1 d
    rw [hcf, hcvImpl] at this
    exact this hd
  have hAevalIdentity_28 : ∀ y ∈ S, ∃ d : Space C.R, ∑ i, d i • spaceInProof_12 C.toPair y i = comapEqOne (spaceInProof_7 C.toPair y) ∧
      Matrix.of (H y) *ᵥ ∑ i, d i • spaceInProof_9 C.toPair y i = 0 := by
    intro y hy
    obtain ⟨d, hdfImpl, hRangeNotMem⟩ := (C.fibre y hy.1).2.2.2.1
    rw [hcf] at hdfImpl
    rw [hcvImpl] at hRangeNotMem
    refine ⟨((Real.sqrt (detIdentity (spaceInProof_7 C.toPair y)))⁻¹ : ℂ) • d, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [hRangeNotMem]
      rfl
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [hdfImpl, Matrix.mulVec_smul, polynomialEval_20 y hy.1, smul_zero]
  have hform : ∀ y ∈ C.pts, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → Space C.R), y ∈ S → h.IsHermitian →
      (∀ ξ : Space C.P, ξ ⬝ᵥ comapEqOne (spaceInProof_7 C.toPair y) = 0 →
        detIdentity (fun j => ξ ⬝ᵥ ∑ i, c j i • spaceInProof_12 C.toPair y i) = distBound_4 h fun i => ξ ⬝ᵥ spaceInProof_12 C.toPair y i) →
      ∑ j, C.natDegreeIdentity δ φ y (sumEqRange C.field y (c j)) = (Matrix.of (H y) * matrixInProof_205 (spaceInProof_9 C.toPair y) h).trace.re := by
    intro y hy h c hyS hh hξ
    simp only [(hH y hy).2, hcf]
    exact distBoundEqMatrix_2 (hv1 y hyS) (hH y hy).1 hh (hkerImpl y hy) (hAevalIdentity_28 y hyS) hξ
  have hΓ : ∀ y ∈ S, ∀ (h : Matrix (Fin C.R) (Fin C.R) ℂ) (c : Fin n → Space C.R), h.IsHermitian →
      (∀ ξ : Space C.P, ξ ⬝ᵥ comapEqOne (spaceInProof_7 C.toPair y) = 0 →
        detIdentity (fun j => ξ ⬝ᵥ ∑ i, c j i • spaceInProof_12 C.toPair y i) = distBound_4 h fun i => ξ ⬝ᵥ spaceInProof_12 C.toPair y i) →
      cardEqT (C.finrankEqLogHeight y c) = detIdentity (spaceInProof_7 C.toPair y) * submatrixDet_2 n (matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair y)) *
        matrixInProof_205 (spaceInProof_12 C.toPair y) h * matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair y))) := by
    intro y hy h c hh hξ
    rw [hAevalEqAlgebraMap_3, transvectionInProof_6 y hy, spaceEqSubmatrixDet fderivInProof_19 (hv1 y hy) hh hξ]
  have hconv : ∀ y ∈ S, Convex ℝ {h | h.IsHermitian ∧ SpaceDetIdentityCondition_2 C.toPair H φ y h} := by
    rintro y hyS c₁ ⟨hh₁, ⟨m₁, hm₁, smulRe_3⟩, hΦ₁, hSubMembershipBound⟩ c₂ ⟨hh₂, ⟨m₂, hm₂, smulRe_2⟩, hΦ₂, smulRe⟩ a b ha hb hab
    have hy := hyS.1
    obtain ⟨c, hc⟩ := (sigmaInProof_5 N n C.toPair y hy).1
    have hValuationEqOne_4 : ∀ i, spaceInProof_12 C.toPair y i ∈ Submodule.span ℂ (Set.range
        (Fin.cons (comapEqOne (spaceInProof_7 C.toPair y)) fun j => ∑ k, c j k • spaceInProof_12 C.toPair y k :
          Fin (n + 1) → Space C.P)) := by
      intro i
      obtain ⟨a₀, a', hwa, -⟩ := ((sigmaInProof_5 N n C.toPair y hy).2.1 c hc).1 (Pi.single i 1)
      have hwi : sumEqRange C.value y (Pi.single i 1) = spaceInProof_12 C.toPair y i := by
        rw [hcvImpl]
        simp [Pi.single_apply]
      have hSpaceMemSubmodule : spaceInProof_7 C.toPair y ∈ Submodule.span ℂ (Set.range
          (Fin.cons (comapEqOne (spaceInProof_7 C.toPair y)) fun j => ∑ k, c j k • spaceInProof_12 C.toPair y k :
            Fin (n + 1) → Space C.P)) := by
        have h0 : comapEqOne (spaceInProof_7 C.toPair y) ∈ Submodule.span ℂ (Set.range
            (Fin.cons (comapEqOne (spaceInProof_7 C.toPair y)) fun j => ∑ k, c j k • spaceInProof_12 C.toPair y k :
              Fin (n + 1) → Space C.P)) := Submodule.subset_span ⟨0, by simp⟩
        have h1 := Submodule.smul_mem _ (Real.sqrt (detIdentity (spaceInProof_7 C.toPair y)) : ℂ) h0
        rwa [← uEqSqrt (hu0 y hyS)] at h1
      rw [← hwi, hwa, hAevalEqAlgebraMap_3, Fin.cons_zero]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ hSpaceMemSubmodule)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
      simp [hcvImpl]
    obtain ⟨U, M, extInProof_24⟩ := matrixEqMul_35 (hv1 y hyS) hValuationEqOne_4
    have hpos : 0 < Real.exp (-φ y) / detIdentity (spaceInProof_7 C.toPair y) := div_pos (Real.exp_pos _) (hnuImpl y hyS)
    refine ⟨(isHermitianInProof_2 hh₁ a).add (isHermitianInProof_2 hh₂ b), ⟨a * m₁ + b * m₂, ?_, fun x => ?_⟩, ?_, ?_⟩
    · rcases ha.lt_or_eq with ha' | ha'
      · positivity
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hm₂
    · rw [starIdentity_21]
      nlinarith [mul_le_mul_of_nonneg_left (smulRe_3 x) ha, mul_le_mul_of_nonneg_left (smulRe_2 x) hb]
    · show (Matrix.of (H y) * matrixInProof_205 (spaceInProof_9 C.toPair y) (a • c₁ + b • c₂)).trace.re < n
      rw [matrixIdentity_487]
      have h1 : a * (Matrix.of (H y) * matrixInProof_205 (spaceInProof_9 C.toPair y) c₁).trace.re ≤ a * n :=
        mul_le_mul_of_nonneg_left hΦ₁.le ha
      have h2 : b * (Matrix.of (H y) * matrixInProof_205 (spaceInProof_9 C.toPair y) c₂).trace.re ≤ b * n :=
        mul_le_mul_of_nonneg_left hΦ₂.le hb
      rcases ha.lt_or_eq with ha' | ha'
      · nlinarith [mul_lt_mul_of_pos_left hΦ₁ ha']
      · subst ha'; simp only [zero_add] at hab; subst hab; simpa using hΦ₂
    · have hX : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, c.IsHermitian → (∃ m > 0, ∀ x : Space C.R,
          m * detIdentity x ≤ (star x ⬝ᵥ c *ᵥ x).re) → (Mᴴ * cᵀ * M).PosSemidef := by
        rintro c hc ⟨m, hm, hCastNonnegIdentity⟩
        exact (posDefInProof_8 hc hm hCastNonnegIdentity).posSemidef.transpose.conjTranspose_mul_mul_same M
      have hMatrixPosSemidef : ∀ c : Matrix (Fin C.R) (Fin C.R) ℂ, (Mᴴ * cᵀ * M).PosSemidef →
          submatrixDet_2 n (matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair y)) * matrixInProof_205 (spaceInProof_12 C.toPair y) c *
            matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair y))) = (Mᴴ * cᵀ * M).det.re * cardEqT (N := C.P) (fun a l => U l a) :=
        fun c hc => by rw [extInProof_24 c, submatrixDetEqDet fderivInProof_19 U hc]
      have hP₁ := hX c₁ hh₁ ⟨m₁, hm₁, smulRe_3⟩
      have hP₂ := hX c₂ hh₂ ⟨m₂, hm₂, smulRe_2⟩
      have hSmulRe := hMatrixPosSemidef c₁ hP₁ ▸ hSubMembershipBound
      have hSmulRe_2 := hMatrixPosSemidef c₂ hP₂ ▸ smulRe
      have schemeAt_5 : 0 ≤ (Mᴴ * c₁ᵀ * M).det.re := by
        have := hP₁.det_nonneg
        exact (Complex.nonneg_iff.1 this).1
      have hg : 0 < cardEqT (N := C.P) (fun a l => U l a) := by
        by_contra hg
        push Not at hg
        have := mul_nonpos_of_nonneg_of_nonpos schemeAt_5 hg
        linarith
      have hsum : Mᴴ * (a • c₁ + b • c₂)ᵀ * M = ∑ i : Fin 2, ![a, b] i • ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M] i := by
        simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
      have hlt := aLtDet (n := n) Finset.univ ![a, b] ![Mᴴ * c₁ᵀ * M, Mᴴ * c₂ᵀ * M]
        (fun i _ => by fin_cases i <;> simp [ha, hb]) (by simp [hab])
        (fun i _ => by fin_cases i <;> simp [hP₁, hP₂]) (div_pos hpos hg)
        (fun i _ => by
          fin_cases i
          · simpa using (div_lt_iff₀ hg).2 hSmulRe
          · simpa using (div_lt_iff₀ hg).2 hSmulRe_2)
      have hSphereMembership_4 : (Mᴴ * (a • c₁ + b • c₂)ᵀ * M).PosSemidef := hsum ▸ by
        simpa using (hP₁.smul ha).add (hP₂.smul hb)
      show Real.exp (-φ y) / detIdentity (spaceInProof_7 C.toPair y) < submatrixDet_2 n
        (matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair y)) * matrixInProof_205 (spaceInProof_12 C.toPair y) (a • c₁ + b • c₂) *
          matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair y)))
      rw [hMatrixPosSemidef _ hSphereMembership_4, hsum]
      exact (div_lt_iff₀ hg).1 hlt
  have hopen : ∀ y ∈ S, ∀ h, SpaceDetIdentityCondition_2 C.toPair H φ y h →
      ∀ᶠ p in 𝓝 (y, h), p.1 ∈ S → SpaceDetIdentityCondition_2 C.toPair H φ p.1 p.2 := by
    rintro y hyS h ⟨⟨m, hm, hCastNonnegIdentity⟩, hΦ, hΓ⟩
    have hy := hyS.1
    have hscImpl : Continuous fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ => spaceInProof_9 C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.field i l)).comp continuous_fst
    have hwc : Continuous fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ => spaceInProof_12 C.toPair p.1 :=
      continuous_pi fun i => continuous_pi fun l => (MvPolynomial.continuous_eval (C.value i l)).comp continuous_fst
    have huc : Continuous fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ => spaceInProof_7 C.toPair p.1 :=
      continuous_pi fun l => (MvPolynomial.continuous_eval (C.euler l)).comp continuous_fst
    have hF : Continuous fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ => matrixInProof_205 (spaceInProof_9 C.toPair p.1) p.2 :=
      (spaceGtMatrix (N := N) (R := C.R)).comp (hscImpl.prodMk continuous_snd)
    have hContinuousIdentity : Continuous fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ => matrixInProof_205 (spaceInProof_12 C.toPair p.1) p.2 :=
      Continuous.comp (g := fun q : (Fin C.R → Space C.P) × Matrix (Fin C.R) (Fin C.R) ℂ => matrixInProof_205 q.1 q.2)
        (f := fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ => (spaceInProof_12 C.toPair p.1, p.2))
        spaceGtMatrix (hwc.prodMk continuous_snd)
    have hT : ∀ p ∈ {p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}, p.1 ∈ C.pts := fun p hp => hp.1
    have hAevalEqAlgebraMap_4 : ContinuousWithinAt (fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ => Matrix.of (H p.1))
        {p | p.1 ∈ S} (y, h) :=
      ContinuousWithinAt.comp (f := Prod.fst) (x := (y, h)) (hHc y hy) continuous_fst.continuousWithinAt hT
    have hContinuousGt : Continuous fun q : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        (q.1 * q.2).trace.re :=
      Complex.continuous_re.comp ((continuous_fst.matrix_mul continuous_snd).matrix_trace)
    have hContinuousWithinAtGt : ContinuousWithinAt (fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (Matrix.of (H p.1) * matrixInProof_205 (spaceInProof_9 C.toPair p.1) p.2).trace.re) {p | p.1 ∈ S} (y, h) :=
      ContinuousAt.comp_continuousWithinAt (x := (y, h))
        (f := fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ =>
          ((Matrix.of (H p.1) : Matrix (Fin N) (Fin N) ℂ), matrixInProof_205 (spaceInProof_9 C.toPair p.1) p.2))
        hContinuousGt.continuousAt (hAevalEqAlgebraMap_4.prodMk hF.continuousWithinAt)
    have hφw : ContinuousWithinAt (fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        Real.exp (-φ p.1) / detIdentity (spaceInProof_7 C.toPair p.1)) {p | p.1 ∈ S} (y, h) := by
      have : ContinuousWithinAt φ C.pts y :=
        (hsup.1.1.continuousOn.mono fun z hz => hz.1) y hy
      exact ((this.comp continuous_fst.continuousWithinAt hT).neg.rexp).div
        (continuousDetIdentity.comp huc).continuousWithinAt (hnuImpl y hyS).ne'
    have hN : ContinuousAt (fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ => comapEqOne (spaceInProof_7 C.toPair p.1))
        (y, h) :=
      ContinuousAt.comp (g := comapEqOne) (f := fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ => spaceInProof_7 C.toPair p.1)
        (x := (y, h)) (continuousAtInProof_5 (hu0 y hyS)) huc.continuousAt
    have hq : Continuous fun q : Space C.P × Matrix (Fin C.P) (Fin C.P) ℂ =>
        submatrixDet_2 n (matrixInProof_218 q.1 * q.2 * matrixInProof_218 q.1) :=
      continuousSubmatrixDet.comp (((continuousMatrix_2.comp continuous_fst).matrix_mul continuous_snd).matrix_mul
        (continuousMatrix_2.comp continuous_fst))
    have hQuotientEqCircleMap : ContinuousAt (fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ => submatrixDet_2 n
        (matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair p.1)) * matrixInProof_205 (spaceInProof_12 C.toPair p.1) p.2 *
          matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair p.1)))) (y, h) :=
      hq.continuousAt.comp (f := fun p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ =>
        (comapEqOne (spaceInProof_7 C.toPair p.1), matrixInProof_205 (spaceInProof_12 C.toPair p.1) p.2)) (hN.prodMk hContinuousIdentity.continuousAt)
    have h1 : ∀ᶠ p in 𝓝[{p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        (Matrix.of (H p.1) * matrixInProof_205 (spaceInProof_9 C.toPair p.1) p.2).trace.re < n :=
      hContinuousWithinAtGt.eventually_lt continuousWithinAt_const hΦ
    have h2 : ∀ᶠ p in 𝓝[{p : Space N × Matrix (Fin C.R) (Fin C.R) ℂ | p.1 ∈ S}] (y, h),
        Real.exp (-φ p.1) / detIdentity (spaceInProof_7 C.toPair p.1) < submatrixDet_2 n
          (matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair p.1)) * matrixInProof_205 (spaceInProof_12 C.toPair p.1) p.2 *
            matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair p.1))) :=
      hφw.eventually_lt hQuotientEqCircleMap.continuousWithinAt hΓ
    have h3 := (continuous_snd.tendsto (y, h)).eventually (spaceLeStar hm hCastNonnegIdentity)
    have h12 := eventually_nhdsWithin_iff.1 (h1.and h2)
    filter_upwards [h12, h3] with p hp hp3 hpS
    exact ⟨⟨m / 2, by positivity, hp3⟩, (hp hpS).1, (hp hpS).2⟩
  have hNeInProof : ∀ y ∈ S, ∃ h, h.IsHermitian ∧ SpaceDetIdentityCondition_2 C.toPair H φ y h := by
    intro y hyS
    have hy := hyS.1
    have hy1 := hyS.2
    obtain ⟨c, hc, hToPair_8, hToPair_7⟩ := hsup.2 y hy
    set S' : Matrix (Fin n) (Fin C.R) ℂ := Matrix.of c with hS'
    have hξ : ∀ ξ : Space C.P, detIdentity (fun j => ξ ⬝ᵥ ∑ i, c j i • spaceInProof_12 C.toPair y i) =
        distBound_4 (S'ᴴ * S') fun i => ξ ⬝ᵥ spaceInProof_12 C.toPair y i := by
      intro ξ
      rw [distBoundEqDetIdentity]
      congr 1
      funext j
      rw [dotProduct_sum]
      simp only [Matrix.mulVec, dotProduct, S', Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    have hIsHermitianEqMatrix : (S'ᴴ * S').IsHermitian := Matrix.isHermitian_conjTranspose_mul_self S'
    rw [hform y hy (S'ᴴ * S') c hyS hIsHermitianEqMatrix fun ξ _ => hξ ξ] at hToPair_8
    rw [hy1, one_pow, mul_one, hΓ y hyS (S'ᴴ * S') c hIsHermitianEqMatrix fun ξ _ => hξ ξ] at hToPair_7
    have hExpLtSubmatrixDet_2 : Real.exp (-φ y) / detIdentity (spaceInProof_7 C.toPair y) < submatrixDet_2 n
        (matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair y)) * matrixInProof_205 (spaceInProof_12 C.toPair y) (S'ᴴ * S') *
          matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair y))) := by
      rw [div_lt_iff₀ (hnuImpl y hyS)]
      linarith
    have hcont : Continuous fun t : ℝ => S'ᴴ * S' + t • (1 : Matrix (Fin C.R) (Fin C.R) ℂ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hMatrixEqBy_3 : ∀ᶠ t in 𝓝 (0 : ℝ),
        (Matrix.of (H y) * matrixInProof_205 (spaceInProof_9 C.toPair y) (S'ᴴ * S' + t • 1)).trace.re < n := by
      have : Continuous fun t : ℝ => (Matrix.of (H y) * matrixInProof_205 (spaceInProof_9 C.toPair y) (S'ᴴ * S' + t • 1)).trace.re :=
        Complex.continuous_re.comp ((continuous_const.matrix_mul
          (spaceGtMatrix.comp (continuous_const.prodMk hcont))).matrix_trace)
      exact this.continuousAt.eventually_lt continuousAt_const (by simpa using hToPair_8)
    have hExpLtSubmatrixDet : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (-φ y) / detIdentity (spaceInProof_7 C.toPair y) < submatrixDet_2 n
        (matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair y)) * matrixInProof_205 (spaceInProof_12 C.toPair y) (S'ᴴ * S' + t • 1) *
          matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair y))) := by
      have : Continuous fun t : ℝ => submatrixDet_2 n (matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair y)) *
          matrixInProof_205 (spaceInProof_12 C.toPair y) (S'ᴴ * S' + t • 1) * matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair y))) :=
        continuousSubmatrixDet.comp ((continuous_const.matrix_mul
          (spaceGtMatrix.comp (continuous_const.prodMk hcont))).matrix_mul continuous_const)
      exact continuousAt_const.eventually_lt this.continuousAt (by simpa using hExpLtSubmatrixDet_2)
    have logHeightLeFinrank : ∀ᶠ t in 𝓝[>] (0 : ℝ), _ := nhdsWithin_le_nhds (hMatrixEqBy_3.and hExpLtSubmatrixDet)
    obtain ⟨t, ⟨hAndSelfMemNhdsWithin_2, hAndSelfMemNhdsWithin⟩, ht⟩ := (logHeightLeFinrank.and self_mem_nhdsWithin).exists
    refine ⟨S'ᴴ * S' + t • 1, hIsHermitianEqMatrix.add (isHermitianInProof_2 Matrix.isHermitian_one t), ⟨t, ht, fun x => ?_⟩,
      hAndSelfMemNhdsWithin_2, hAndSelfMemNhdsWithin⟩
    have := distBoundEqDetIdentity S' x
    unfold distBound_4 at this
    have hx : 0 ≤ detIdentity (S' *ᵥ x) := Finset.sum_nonneg fun _ _ => by positivity
    have hxx : (star x ⬝ᵥ x).re = detIdentity x := by
      simp only [detIdentity, dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, Complex.add_re,
      Complex.smul_re, smul_eq_mul, hxx]
    linarith
  have complexInProof_22 : ∀ y ∈ S, ∀ h, SpaceDetIdentityCondition_2 C.toPair H φ y h → ∀ a : ℂ, ‖a‖ = 1 → a • y ∈ S →
      SpaceDetIdentityCondition_2 C.toPair H φ (a • y) h := by
    rintro y ⟨hy, hy1⟩ h ⟨hCastNonnegIdentity, hΦ, hΓ⟩ a ha ⟨hay, -⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨hdfImpl, hRangeNotMem, hde⟩ := C.degrees
    have hsa : spaceInProof_9 C.toPair (a • y) = fun i => a ^ C.e • spaceInProof_9 C.toPair y i := by
      funext i l
      simp [spaceInProof_9, mvPolynomialIdentity_5 (hdfImpl i l) a y, smul_eq_mul]
    have hwa : spaceInProof_12 C.toPair (a • y) = fun i => a ^ (C.e + C.k) • spaceInProof_12 C.toPair y i := by
      funext i l
      simp [spaceInProof_12, mvPolynomialIdentity_5 (hRangeNotMem i l) a y, smul_eq_mul]
    have hua : spaceInProof_7 C.toPair (a • y) = a ^ (C.k + 1) • spaceInProof_7 C.toPair y := by
      funext l
      simp [spaceInProof_7, mvPolynomialIdentity_5 (hde l) a y, smul_eq_mul]
    have hae : ∀ m : ℕ, ‖a ^ m‖ = 1 := fun m => by rw [norm_pow, ha, one_pow]
    have hAnalyticOnNhdEqIsOpenBall : Matrix.of (H (a • y)) = Matrix.of (H y) := by
      refine isHermitianSpaceEq (hH _ hay).1 (hH y hy).1 fun V => ?_
      rw [← (hH _ hay).2, ← (hH y hy).2]
      have := ((hb0Impl y hy).2 (a⁻¹ • V)).2.2 a 0 ha0
      rw [zero_smul, add_zero, smul_smul, mul_inv_cancel₀ ha0, one_smul] at this
      rw [this, (hH y hy).2, (hH y hy).2, distBoundIdentity, norm_inv, ha, inv_one, one_pow, one_mul]
    have hφa : φ (a • y) = φ y := hsup.1.2 a y ha0
    refine ⟨hCastNonnegIdentity, ?_, ?_⟩
    · show (Matrix.of (H (a • y)) * matrixInProof_205 (spaceInProof_9 C.toPair (a • y)) h).trace.re < n
      rw [hAnalyticOnNhdEqIsOpenBall, hsa, matrixIdentity_291 _ _ (hae _)]
      exact hΦ
    · show Real.exp (-φ (a • y)) / detIdentity (spaceInProof_7 C.toPair (a • y)) < submatrixDet_2 n
        (matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair (a • y))) * matrixInProof_205 (spaceInProof_12 C.toPair (a • y)) h *
          matrixInProof_218 (comapEqOne (spaceInProof_7 C.toPair (a • y))))
      rw [hφa, hua, unfoldNormIdentityEq _ (hae _), matrixIdentity_344 _ (hae _), normIdentity_3, hae, one_pow, one_mul, hwa,
        matrixIdentity_291 _ _ (hae _)]
      exact hΓ
  obtain ⟨hc, hcSImpl⟩ := mvPolynomialMemMatrix hcpt (fun y hy => hy.2) _ hconv hopen hNeInProof complexInProof_22
  refine ⟨hc, fun y hy hy1 => ?_⟩
  have hyS : y ∈ S := ⟨hy, hy1⟩
  obtain ⟨hIsHermitianEqMatrix, ⟨m, hm, hCastNonnegIdentity⟩, hΦ, hToPair_6⟩ := hcSImpl y hyS
  refine ⟨posDefInProof_8 hIsHermitianEqMatrix hm hCastNonnegIdentity, fun c _ hξ => ⟨?_, ?_⟩⟩
  · have hAevalIffEval : ∀ ξ : Space C.P, ξ ⬝ᵥ comapEqOne (spaceInProof_7 C.toPair y) = 0 →
        detIdentity (fun j => ξ ⬝ᵥ ∑ i, c j i • spaceInProof_12 C.toPair y i) =
          distBound_4 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ spaceInProof_12 C.toPair y i := fun ξ hValueNeZero_17 => by
      have := hξ ξ (hToPairIdentity y hyS ξ hValueNeZero_17)
      simp only [hcvImpl] at this
      exact this
    rw [hform y hy _ c hyS hIsHermitianEqMatrix hAevalIffEval]
    exact hΦ.le
  · have hAevalIffEval : ∀ ξ : Space C.P, ξ ⬝ᵥ comapEqOne (spaceInProof_7 C.toPair y) = 0 →
        detIdentity (fun j => ξ ⬝ᵥ ∑ i, c j i • spaceInProof_12 C.toPair y i) =
          distBound_4 (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (hc i j))
            fun i => ξ ⬝ᵥ spaceInProof_12 C.toPair y i := fun ξ hValueNeZero_17 => by
      have := hξ ξ (hToPairIdentity y hyS ξ hValueNeZero_17)
      simp only [hcvImpl] at this
      exact this
    rw [hΓ y hyS _ c hIsHermitianEqMatrix hAevalIffEval]
    rw [div_lt_iff₀ (hnuImpl y hyS)] at hToPair_6
    linarith

end Arithmetic.Hyperbolic.Log
