module

public import P.ThetaIntegralModels.ThetaConstants.Congr
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Round
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PosDefIsUnitTheory.DependsOnMeasureCondition

open Matrix

def comapIffValuation_2 {R : Type*} {g : ℕ} (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => R) (Fin.cases (motive := fun _ => R) a u j)
      (fun i' => Fin.cases (motive := fun _ => R) (v i') (B i') j) i

section Block

variable {R : Type*} {g : ℕ}

@[simp] theorem aIdentity_201 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    comapIffValuation_2 a u v B 0 0 = a := by simp [comapIffValuation_2]

@[simp] theorem succIdentity_23 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (j : Fin g) :
    comapIffValuation_2 a u v B 0 j.succ = u j := by simp [comapIffValuation_2]

@[simp] theorem succIdentity_32 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i : Fin g) :
    comapIffValuation_2 a u v B i.succ 0 = v i := by simp [comapIffValuation_2]

@[simp] theorem succIdentity_25 (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i j : Fin g) :
    comapIffValuation_2 a u v B i.succ j.succ = B i j := by simp [comapIffValuation_2]

theorem aEqB_160 {A B : Matrix (Fin (g + 1)) (Fin (g + 1)) R} (h00Impl : A 0 0 = B 0 0)
    (h0s : ∀ j : Fin g, A 0 j.succ = B 0 j.succ) (hs0 : ∀ i : Fin g, A i.succ 0 = B i.succ 0)
    (hss : ∀ i j : Fin g, A i.succ j.succ = B i.succ j.succ) : A = B := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact h00Impl
  · exact h0s j
  · exact hs0 i
  · exact hss i j

@[simp] theorem submatrixEqB (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (comapIffValuation_2 a u v B).submatrix Fin.succ Fin.succ = B := by
  ext i j; simp

theorem vecMulVecApplyEq (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (comapIffValuation_2 a u v B)ᵀ = comapIffValuation_2 a v u Bᵀ := by
  apply aEqB_160 <;> intros <;> simp

theorem algebraMapIdentity_114 {S : Type*} (f : R → S) (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (comapIffValuation_2 a u v B).map f = comapIffValuation_2 (f a) (fun j => f (u j)) (fun i => f (v i)) (B.map f) := by
  apply aEqB_160 <;> intros <;> simp

theorem mulEqVecMulVec [CommRing R] (a a' : R) (u v u' v' : Fin g → R) (B B' : Matrix (Fin g) (Fin g) R) :
    comapIffValuation_2 a u v B * comapIffValuation_2 a' u' v' B' =
      comapIffValuation_2 (a * a' + u ⬝ᵥ v') (a • u' + u ᵥ* B') (a' • v + B *ᵥ v') (vecMulVec v u' + B * B') := by
  apply aEqB_160 <;> intros <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, vecMul, mulVec, vecMulVec_apply]; try ring)

theorem detIdentity_66 [CommRing R] (a : R) (u : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (comapIffValuation_2 a u 0 B).det = a * B.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove_zero]

theorem matrixIdentity_880 [CommRing R] : (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) R) = comapIffValuation_2 1 0 0 1 := by
  apply aEqB_160
  · simp
  · intro j; simp [one_apply, (Fin.succ_ne_zero j).symm]
  · intro i; simp [one_apply, Fin.succ_ne_zero i]
  · intro i j; simp [one_apply]

theorem diagonalIdentity_21 [CommRing R] (y : R) (d : Fin g → R) :
    diagonal (Fin.cons y d : Fin (g + 1) → R) = comapIffValuation_2 y 0 0 (diagonal d) := by
  apply aEqB_160
  · simp
  · intro j; simp [(Fin.succ_ne_zero j).symm]
  · intro i; simp [Fin.succ_ne_zero i]
  · intro i j; simp [diagonal_apply]

end Block

theorem detIdentity_63 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) U
  simpa [RingHom.mapMatrix_apply] using h.symm

theorem matrixMulApplyEq_2 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) :
    (U * W).map ((↑) : ℤ → ℝ) = U.map ((↑) : ℤ → ℝ) * W.map ((↑) : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

theorem mulIdentity_1483 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    congr (U * W) Y = congr W (congr U Y) := by
  simp only [congr, matrixMulApplyEq_2, transpose_mul, Matrix.mul_assoc]

theorem posDefInProof_23 {n : ℕ} {P Y : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) (hY : Y.PosDef) :
    (Pᵀ * Y * P).PosDef := by
  have hinj : Function.Injective P.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hP)
  simpa [conjTranspose_eq_transpose_of_trivial] using hY.conjTranspose_mul_mul_same hinj

theorem posDefInProof_24 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef) : (congr U Y).PosDef := by
  have hdetImpl : IsUnit (U.map ((↑) : ℤ → ℝ)).det := by
    rw [detIdentity_63]; simpa using hU.map (Int.castRingHom ℝ)
  exact posDefInProof_23 hdetImpl hY

def matrixInProof_17 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℤ) : ℝ :=
  (fun i => (x i : ℝ)) ⬝ᵥ Y *ᵥ (fun i => (x i : ℝ))

theorem matrixIdentity_1063 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    congr U Y i i = matrixInProof_17 Y (fun k => U k i) := by
  simp only [congr, matrixInProof_17, Matrix.mul_apply, transpose_apply, map_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem normBoundInProof_202 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : Fin n → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : Fin n → ℝ => x ⬝ᵥ Y *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x 0]⟩
  · obtain ⟨x0, hx0, hminImpl⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
    have hPadicAlgClIdentity : ‖x0‖ = 1 := by simpa using hx0
    have hX0Distinct : x0 ≠ 0 := fun h => by simp [h] at hPadicAlgClIdentity
    have hpos : 0 < x0 ⬝ᵥ Y *ᵥ x0 := by simpa using hY.dotProduct_mulVec_pos hX0Distinct
    refine ⟨_, hpos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    have h1 := isMinOn_iff.mp hminImpl _ hu
    have key : (‖x‖⁻¹ • x) ⬝ᵥ Y *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
      simp [Matrix.mulVec_smul, smul_eq_mul]; ring
    simp only [key] at h1
    calc (x0 ⬝ᵥ Y *ᵥ x0) * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x ⬝ᵥ Y *ᵥ x := by field_simp

theorem existsMatrixIsUnit_4 {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧
      ∀ U' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U'.det → congr U Y 0 0 ≤ congr U' Y 0 0 := by
  obtain ⟨m, hm, hMBound_7⟩ := normBoundInProof_202 Y hY
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = congr 1 Y 0 0 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ⌈1 + B / m⌉ := ⟨_, rfl⟩
  let s : Set (Fin (n + 1) → ℤ) :=
    {x | (∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧ (fun k => U k 0) = x) ∧ matrixInProof_17 Y x ≤ B}
  have hfin : s.Finite := by
    refine (Fintype.piFinset fun _ => Finset.Icc (-K) K).finite_toSet.subset ?_
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 : m * ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B := le_trans (hMBound_7 _) hx.2
    have h2 : |(x i : ℝ)| ≤ ‖(fun k => (x k : ℝ))‖ := by
      have := norm_le_pi_norm (fun k => (x k : ℝ)) i
      simpa [Real.norm_eq_abs] using this
    have h3 : ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B / m := by
      rw [le_div_iff₀ hm]; linarith
    have h4 : |(x i : ℝ)| ≤ 1 + B / m := by
      nlinarith [abs_nonneg (x i : ℝ), norm_nonneg (fun k => (x k : ℝ))]
    have h5 : |(x i : ℝ)| ≤ (K : ℝ) := by rw [hK]; exact h4.trans (Int.le_ceil _)
    have h6Impl : |x i| ≤ K := by exact_mod_cast h5
    exact abs_le.mp h6Impl
  have hNeInProof : s.Nonempty :=
    ⟨fun k => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) k 0, ⟨1, by simp, rfl⟩,
      by rw [hB, matrixIdentity_1063]⟩
  obtain ⟨a, ⟨⟨U, hU, rfl⟩, hALeB⟩, hExistsMinImageMatrix⟩ := Set.exists_min_image s (matrixInProof_17 Y) hfin hNeInProof
  refine ⟨U, hU, fun U' hU' => ?_⟩
  rw [matrixIdentity_1063, matrixIdentity_1063]
  by_cases h : matrixInProof_17 Y (fun k => U' k 0) ≤ B
  · exact hExistsMinImageMatrix _ ⟨⟨U', hU', rfl⟩, h⟩
  · linarith [not_le.mp h]

def MatrixPosDefCondition_15 (g : ℕ) : Prop :=
  ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∃ (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, N i i = 1) ∧ (∀ i j, j < i → N i j = 0) ∧
        (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧
        (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧ congr U Y = Nᵀ * diagonal d * N

theorem vecMulVecApply : MatrixPosDefCondition_15 0 := by
  intro Y _
  refine ⟨1, by simp, 1, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, ?_⟩
  ext i; exact i.elim0

theorem diagonalIdentity_16 {g : ℕ} (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ) (hN1 : ∀ i, N i i = 1)
    (hN2 : ∀ i j, j < i → N i j = 0) (j : Fin g) (hj : (j : ℕ) = 0) :
    (Nᵀ * diagonal d * N) j j = d j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [mul_diagonal, hN1]
  · intro k _ hk
    have hlt : j < k := by
      rw [Fin.lt_def, hj]
      exact Nat.pos_of_ne_zero fun h => hk (Fin.ext (h.trans hj.symm))
    simp [mul_diagonal, hN2 k j hlt]
  · simp

theorem posDefPosDef_2 (g : ℕ) (ih : MatrixPosDefCondition_15 g) : MatrixPosDefCondition_15 (g + 1) := by
  intro Y hY
  obtain ⟨U0Impl, hU0Impl, hminImpl⟩ := existsMatrixIsUnit_4 Y hY
  obtain ⟨hMap_4, hVecMulVecApply_4⟩ : ∃ hMap_4, hMap_4 = congr U0Impl Y := ⟨_, rfl⟩
  have hHahnSeriesIdentity : hMap_4.PosDef := by rw [hVecMulVecApply_4]; exact posDefInProof_24 U0Impl hU0Impl hY
  obtain ⟨y, cardInProof_146⟩ : ∃ y, y = hMap_4 0 0 := ⟨_, rfl⟩
  obtain ⟨r, aevalCoeff_6⟩ : ∃ r : Fin g → ℝ, r = fun j => hMap_4 0 j.succ := ⟨_, rfl⟩
  obtain ⟨T, hSubmatrixSucc⟩ : ∃ T, T = hMap_4.submatrix Fin.succ Fin.succ := ⟨_, rfl⟩
  have hy : 0 < y := by rw [cardInProof_146]; exact hHahnSeriesIdentity.diag_pos
  have hsym : ∀ i j, hMap_4 j i = hMap_4 i j := fun i j => by simpa using hHahnSeriesIdentity.isHermitian.apply i j
  have hVecMulVecApply_2 : hMap_4 = comapIffValuation_2 y r r T := by
    apply aEqB_160
    · simp [cardInProof_146]
    · intro j; simp [aevalCoeff_6]
    · intro i; simp [aevalCoeff_6, hsym 0 i.succ]
    · intro i j; simp [hSubmatrixSucc]
  obtain ⟨S, consInProof_35⟩ : ∃ S : Matrix (Fin g) (Fin g) ℝ, S = T - vecMulVec (y⁻¹ • r) r := ⟨_, rfl⟩
  have hcan : y • (y⁻¹ • r) = r := smul_inv_smul₀ hy.ne' r
  have argumentInProof_19 : (comapIffValuation_2 1 (-(y⁻¹ • r)) 0 1)ᵀ * hMap_4 * comapIffValuation_2 1 (-(y⁻¹ • r)) 0 1 = comapIffValuation_2 y 0 0 S := by
    rw [hVecMulVecApply_2, vecMulVecApplyEq, mulEqVecMulVec, mulEqVecMulVec]
    have hz : y • -(y⁻¹ • r) + r = 0 := by rw [smul_neg, hcan, neg_add_cancel]
    congr 1
    · simp
    · simp [smul_neg, hcan]
    · simp [smul_neg, hcan]
    · rw [consInProof_35]
      simp only [transpose_one, one_mulVec, smul_neg, hcan,
        neg_add_cancel, Matrix.mul_one, Matrix.one_mul]
      ext i j; simp [vecMulVec_apply]; ring
  have hPosDefEqBy_2 : (comapIffValuation_2 y 0 0 S).PosDef := by
    rw [← argumentInProof_19]
    refine posDefInProof_23 ?_ hHahnSeriesIdentity
    rw [detIdentity_66, det_one, mul_one]; exact isUnit_one
  have hS : S.PosDef := by simpa using hPosDefEqBy_2.submatrix (Fin.succ_injective g)
  obtain ⟨V, hV, N', d', hLeTransIdentity_28, hPowIdentity_54, hCardEqBy_52, hHdIdentity_2, hVecMulVecApply_3, hSV⟩ := ih S hS
  obtain ⟨subringInProof_9, hVr⟩ : ∃ subringInProof_9, subringInProof_9 = V.map ((↑) : ℤ → ℝ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = r ᵥ* subringInProof_9 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin g → ℤ, t = fun j => round (-(y⁻¹ * w j)) := ⟨_, rfl⟩
  obtain ⟨tr, htrImpl⟩ : ∃ tr : Fin g → ℝ, tr = fun j => (t j : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, denInProof_13⟩ : ∃ n : Fin g → ℝ, n = tr + y⁻¹ • w := ⟨_, rfl⟩
  have hn : ∀ j, |n j| ≤ 1 / 2 := by
    intro j
    have h := abs_sub_round (-(y⁻¹ * w j))
    have he : n j = -(-(y⁻¹ * w j) - (round (-(y⁻¹ * w j)) : ℝ)) := by
      simp [denInProof_13, htrImpl, ht]
    rw [he, abs_neg]; exact h
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, W = comapIffValuation_2 1 t 0 V := ⟨_, rfl⟩
  have hIsUnitEqOneMul : IsUnit W.det := by rw [hW, detIdentity_66, one_mul]; exact hV
  have hIsUnitEqDetMul : IsUnit (U0Impl * W).det := by rw [det_mul]; exact hU0Impl.mul hIsUnitEqOneMul
  have hWr : W.map ((↑) : ℤ → ℝ) = comapIffValuation_2 1 tr 0 subringInProof_9 := by
    rw [hW, hVr, htrImpl]
    apply aEqB_160 <;> intros <;> simp
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, N = comapIffValuation_2 1 n 0 N' := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin (g + 1) → ℝ, d = Fin.cons y d' := ⟨_, rfl⟩
  have hQ : N'ᵀ * diagonal d' * N' = subringInProof_9ᵀ * T * subringInProof_9 - vecMulVec (y⁻¹ • w) w := by
    rw [← hSV, congr, ← hVr, consInProof_35, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul,
      mulVec_transpose, hw]
    congr 2
    ext j; simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  have hRHSImpl : Nᵀ * diagonal d * N = comapIffValuation_2 y (y • n) (y • n) (vecMulVec (y • n) n + N'ᵀ * diagonal d' * N') := by
    rw [hN, hd, diagonalIdentity_21, vecMulVecApplyEq, mulEqVecMulVec, mulEqVecMulVec]
    congr 1
    · simp
    · simp
    · simp
    · ext i j; simp [vecMulVec_apply]
  have hEqImpl : congr (U0Impl * W) Y = Nᵀ * diagonal d * N := by
    rw [mulIdentity_1483, ← hVecMulVecApply_4, hRHSImpl]
    change (W.map ((↑) : ℤ → ℝ))ᵀ * hMap_4 * W.map ((↑) : ℤ → ℝ) = _
    rw [hWr, hVecMulVecApply_2, vecMulVecApplyEq, mulEqVecMulVec, mulEqVecMulVec, hQ]
    have hLe_49 : y • n = y • tr + w := by rw [denInProof_13, smul_add, smul_inv_smul₀ hy.ne']
    congr 1
    · simp
    · rw [hLe_49, hw]; simp
    · rw [hLe_49, hw]; simp [mulVec_transpose]
    · rw [Matrix.add_mul, vecMulVec_mul, mulVec_transpose, ← hw]
      ext i j
      simp [vecMulVec_apply, denInProof_13]
      field_simp
      ring
  refine ⟨U0Impl * W, hIsUnitEqDetMul, N, d, ?_, ?_, ?_, ?_, ?_, hEqImpl⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hN]
    · simp [hN, hLeTransIdentity_28]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (Fin.not_lt_zero _)
    · simp [hN]
    · simp only [hN, succIdentity_25]; exact hPowIdentity_54 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · simp only [hN, succIdentity_23]; exact hn j
    · exact absurd hij (Fin.not_lt_zero _)
    · simp only [hN, succIdentity_25]; exact hCardEqBy_52 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [hd] using hy
    · simpa [hd] using hHdIdentity_2 i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · simp at hij
    · have hj : (j : ℕ) = 0 := by simp [Fin.val_succ] at hij; omega
      have hle : congr U0Impl Y 0 0 ≤ congr (U0Impl * W) Y j.succ j.succ := by
        have h := hminImpl ((U0Impl * W).submatrix id (Equiv.swap 0 j.succ)) (by
          rw [det_permute']; exact IsUnit.mul (by simp) hIsUnitEqDetMul)
        rw [matrixIdentity_1063, matrixIdentity_1063]      at h
        rw [matrixIdentity_1063, matrixIdentity_1063]
        simpa [Matrix.submatrix_apply, Equiv.swap_apply_left] using h
      rw [← hVecMulVecApply_4, ← cardInProof_146, hEqImpl, hRHSImpl, succIdentity_25, Matrix.add_apply, vecMulVec_apply,
        diagonalIdentity_16 N' d' hLeTransIdentity_28 hPowIdentity_54 j hj] at hle
      have hnj := hn j
      have hsq : n j * n j ≤ 1 / 4 := by
        have := abs_mul_abs_self (n j)
        nlinarith [abs_nonneg (n j)]
      have hVecMulVecApply := hHdIdentity_2 j
      simp only [hd, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at hle ⊢
      nlinarith [mul_le_mul_of_nonneg_left hsq hy.le]
    · simp [Fin.val_succ] at hij
    · simp only [hd, Fin.cons_succ]
      exact hVecMulVecApply_3 i j (by simpa [Fin.val_succ] using hij)

theorem succInProof_3 : MatrixPosDefCondition_7 := by
  intro g
  induction g with
  | zero => exact vecMulVecApply
  | succ g ih => exact posDefPosDef_2 g ih

end PosDefIsUnitTheory.DependsOnMeasureCondition
