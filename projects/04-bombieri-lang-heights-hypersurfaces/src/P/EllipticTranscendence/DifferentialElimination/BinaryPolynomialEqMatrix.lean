import Mathlib
import P.EllipticTranscendence.DifferentialElimination.PowerSeriesDerivation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.M.FalseMainTheory

open Matrix

noncomputable section

def CharZeroDerivationCondition_30 : Prop :=
  ∀ (zilberPinkHeightsIdentity K : Type) [Field zilberPinkHeightsIdentity] [CharZero zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K]
    (s : K) (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l : K), UltrafilterTendstoTendstoCharZero s ddImpl l →
    ∀ r : K, 2 * l * (l - 1) * ddImpl r + ddImpl l * (l ^ 2 - l + r ^ 2) ≠ 0

section Field

variable {zilberPinkHeightsIdentity K : Type*} [Field zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K]

def colIdentity (n m : Fin 3 → K) : Fin 3 → K :=
  ![2 * (n 1 * m 0 - n 0 * m 1), n 2 * m 0 - n 0 * m 2, 2 * (n 2 * m 1 - n 1 * m 2)]

def binaryPolynomialEqMatrix (n m p : Fin 3 → K) : K :=
  n 0 * (m 1 * p 2 - m 2 * p 1) - n 1 * (m 0 * p 2 - m 2 * p 0) + n 2 * (m 0 * p 1 - m 1 * p 0)

theorem valueEqZero_1459 (ddImpl : Derivation zilberPinkHeightsIdentity K K) : ddImpl (2 : K) = 0 := by
  simpa using ddImpl.map_natCast 2

theorem addIdentity_796 (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l : K) (n : Fin 3 → K) :
    matrixMulVec ddImpl l n 0 = ddImpl (n 0) - ddImpl l * (2 * IsogenyEstimates.a l * n 1) ∧
    matrixMulVec ddImpl l n 1 = ddImpl (n 1) - ddImpl l * (-(1 / 2) * n 0 + IsogenyEstimates.a l * n 2) ∧
    matrixMulVec ddImpl l n 2 = ddImpl (n 2) - ddImpl l * (-(2 * (1 / 2)) * n 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matrixMulVec, matrixInProof_135, matrixInProof_162, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem colIdentityIdentity_19 (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l : K) (n m : Fin 3 → K) :
    matrixMulVec ddImpl l (colIdentity n m) = colIdentity (matrixMulVec ddImpl l n) m + colIdentity n (matrixMulVec ddImpl l m) := by
  obtain ⟨a0, a1, a2⟩ := addIdentity_796 ddImpl l (colIdentity n m)
  obtain ⟨n0, n1, n2Impl⟩ := addIdentity_796 ddImpl l n
  obtain ⟨m0, m1, prodEqMul⟩ := addIdentity_796 ddImpl l m
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at a0 ⊢
    rw [a0]; simp only [colIdentity, Pi.add_apply, n0, n1, m0, m1]
    simp [Derivation.leibniz, valueEqZero_1459]; ring
  · simp only [Fin.mk_one, Fin.isValue] at a1 ⊢
    rw [a1]; simp only [colIdentity, Pi.add_apply, n0, n1, n2Impl, m0, m1, prodEqMul]
    simp [Derivation.leibniz, valueEqZero_1459]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue] at a2 ⊢
    rw [a2]; simp only [colIdentity, Pi.add_apply, n1, n2Impl, m1, prodEqMul]
    simp [Derivation.leibniz, valueEqZero_1459]; ring

theorem colIdentityEqZero (n : Fin 3 → K) : colIdentity n n = 0 := by
  funext i; fin_cases i <;> simp [colIdentity, mul_comm]

theorem colIdentityEqMul_2 (n m p : Fin 3 → K) : colIdentity (colIdentity n m) (colIdentity n p) = (-4 * binaryPolynomialEqMatrix n m p) • n := by
  funext i; fin_cases i <;> simp [colIdentity, binaryPolynomialEqMatrix] <;> ring

theorem mIdentity_40 [CharZero K] {n m : Fin 3 → K} (hn : n ≠ 0) (h : colIdentity n m = 0) : ∃ β : K, m = β • n := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [colIdentity] at h0 h1 h2
  by_cases e0 : n 0 = 0
  · by_cases e1 : n 1 = 0
    · have e2 : n 2 ≠ 0 := by
        intro e2; apply hn; funext i; fin_cases i <;> simp [e0, e1, e2]
      refine ⟨m 2 / n 2, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
    · refine ⟨m 1 / n 1, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
  · refine ⟨m 0 / n 0, ?_⟩
    funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)

theorem detIdentity_70 (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l : K) (n : Fin 3 → K) :
    (matrixInProof_256 ddImpl l n).det = binaryPolynomialEqMatrix n (matrixMulVec ddImpl l n) (matrixMulVec ddImpl l (matrixMulVec ddImpl l n)) := by
  simp [matrixInProof_256, Matrix.det_fin_three, binaryPolynomialEqMatrix]; ring

theorem existsColIdentityMIdentity [CharZero K] (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l : K) (n : Fin 3 → K) (hn : n ≠ 0)
    (hd : binaryPolynomialEqMatrix n (matrixMulVec ddImpl l n) (matrixMulVec ddImpl l (matrixMulVec ddImpl l n)) = 0) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ ∃ β : K, matrixMulVec ddImpl l v = β • v := by
  by_cases hc : colIdentity n (matrixMulVec ddImpl l n) = 0
  · obtain ⟨β, hβ⟩ := mIdentity_40 hn hc
    exact ⟨n, hn, β, hβ⟩
  · refine ⟨_, hc, ?_⟩
    apply mIdentity_40 hc
    rw [colIdentityIdentity_19, colIdentityEqZero, zero_add, colIdentityEqMul_2, hd]; simp

end Field

section Main

variable {zilberPinkHeightsIdentity K : Type*} [Field zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K] [CharZero K]

theorem mulEqAdd_133 (ddImpl : Derivation zilberPinkHeightsIdentity K K) (x y z : K) :
    ddImpl (x * y * z) = ddImpl x * y * z + x * ddImpl y * z + x * y * ddImpl z := by
  simp [Derivation.leibniz]; ring

theorem valueEqZero_849 (ddImpl : Derivation zilberPinkHeightsIdentity K K) : ddImpl ((2 : K)⁻¹) = 0 := by
  rw [Derivation.leibniz_inv, valueEqZero_1459]; simp

theorem addIdentity_1095 (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l β : K) (v : Fin 3 → K)
    (hvImpl : matrixMulVec ddImpl l v = β • v) :
    ddImpl (v 0) = β * v 0 + ddImpl l * (2 * IsogenyEstimates.a l * v 1) ∧
    ddImpl (v 1) = β * v 1 + ddImpl l * (-(2⁻¹) * v 0 + IsogenyEstimates.a l * v 2) ∧
    ddImpl (v 2) = β * v 2 - ddImpl l * v 1 := by
  obtain ⟨e0, e1, e2⟩ := addIdentity_796 ddImpl l v
  have h0 := congrFun hvImpl 0
  have h1 := congrFun hvImpl 1
  have h2 := congrFun hvImpl 2
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h0 - e0
  · linear_combination h1 - e1
  · linear_combination h2 - e2

theorem valueNeZero_44 {l : K} (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1) : IsogenyEstimates.a l ≠ 0 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr hl1Impl
  simp [IsogenyEstimates.a, hAlgebraMapNeZero, this]

theorem mulEqOne_134 {l : K} (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1) : 2 * l * (l - 1) * IsogenyEstimates.a l = 1 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr hl1Impl
  simp only [IsogenyEstimates.a]; field_simp

theorem valueNeZero_583 (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l β : K) (v : Fin 3 → K) (hdl : ddImpl l ≠ 0)
    (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1) (hv0Impl : v ≠ 0) (hvImpl : matrixMulVec ddImpl l v = β • v) : v 0 ≠ 0 := by
  obtain ⟨h0, h1, _⟩ := addIdentity_1095 ddImpl l β v hvImpl
  have ha := valueNeZero_44 hAlgebraMapNeZero hl1Impl
  intro e0
  rw [e0] at h0 h1
  simp only [map_zero, mul_zero, zero_add] at h0
  have e1 : v 1 = 0 := by
    rcases mul_eq_zero.mp h0.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  rw [e1] at h1
  simp only [map_zero, mul_zero, zero_add, neg_mul] at h1
  have e2 : v 2 = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  apply hv0Impl; funext i; fin_cases i <;> simp [e0, e1, e2]

theorem mulIdentity_1145 (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l β : K) (v : Fin 3 → K) (hvImpl : matrixMulVec ddImpl l v = β • v) :
    ddImpl (v 1 * v 1 - v 0 * v 2) = 2 * β * (v 1 * v 1 - v 0 * v 2) := by
  obtain ⟨h0, h1, h2⟩ := addIdentity_1095 ddImpl l β v hvImpl
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, h0, h1, h2]; ring

theorem charZeroCharZeroOfInjectiveAlgebra_44 (hM2 : AlgebraicNumbersIsCMCondition) (zilberPinkHeightsIdentity K : Type) [Field zilberPinkHeightsIdentity] [CharZero zilberPinkHeightsIdentity] [Field K]
    [Algebra zilberPinkHeightsIdentity K] (s : K) (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l : K) (hS : UltrafilterTendstoTendstoCharZero s ddImpl l) (β : K)
    (v : Fin 3 → K) (hv0Impl : v ≠ 0) (hvImpl : matrixMulVec ddImpl l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 ≠ 0) : False := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap zilberPinkHeightsIdentity K).injective
  obtain ⟨htrImpl, hfin, hdl, hAlgebraMapNeZero, hl1Impl⟩ := hS
  have he := valueNeZero_583 ddImpl l β v hdl hAlgebraMapNeZero hl1Impl hv0Impl hvImpl
  obtain ⟨h0, h1, h2⟩ := addIdentity_1095 ddImpl l β v hvImpl
  set submoduleMatrix_20 := (v 1 * v 1 - v 0 * v 2)⁻¹ with hDegreeOfNeZero
  have hSubmoduleMatrixIdentity_102 : ddImpl submoduleMatrix_20 = -2 * β * submoduleMatrix_20 := by
    rw [hDegreeOfNeZero, Derivation.leibniz_inv, mulIdentity_1145 ddImpl l β v hvImpl, smul_eq_mul]
    field_simp
  set w : Fin 3 → K := ![-(v 2) * 2⁻¹, v 1, -(v 0) * 2⁻¹] with hw
  let Ψ : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => v i * w j * submoduleMatrix_20
  have hΨ : Ψ.map ddImpl = ddImpl l • (matrixInProof_135 l * Ψ) - ddImpl l • (Ψ * matrixInProof_135 l) := by
    have hSubmoduleMatrixIdentity_7 : ∀ i j, Ψ i j = v i * w j * submoduleMatrix_20 := fun _ _ => rfl
    have hw0 : w 0 = -(v 2) * 2⁻¹ := rfl
    have hw1 : w 1 = v 1 := rfl
    have hw2Impl : w 2 = -(v 0) * 2⁻¹ := rfl
    ext i j
    rw [Matrix.map_apply, hSubmoduleMatrixIdentity_7]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, hSubmoduleMatrixIdentity_7,
      smul_eq_mul, mulEqAdd_133]
    fin_cases i <;> fin_cases j <;>
      simp [matrixInProof_135, matrixInProof_162, hw0, hw1, hw2Impl, Derivation.leibniz, valueEqZero_849, h0, h1, h2, hSubmoduleMatrixIdentity_102] <;> ring
  have := hM2 zilberPinkHeightsIdentity K s ddImpl l l ⟨htrImpl, hfin, hdl, hAlgebraMapNeZero, hl1Impl⟩ hAlgebraMapNeZero hl1Impl Ψ hΨ
  have e : Ψ 0 2 = v 0 * (-(v 0) * 2⁻¹) * submoduleMatrix_20 := rfl
  rw [e] at this
  have hValuationDistinct_37 : submoduleMatrix_20 ≠ 0 := inv_ne_zero hq
  simp [he, hValuationDistinct_37] at this

theorem powEqZero_36 (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l β : K) (v : Fin 3 → K)
    (hdl : ddImpl l ≠ 0) (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1) (hv0Impl : v ≠ 0) (hvImpl : matrixMulVec ddImpl l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 = 0) :
    2 * l * (l - 1) * ddImpl (v 1 / v 0) + ddImpl l * (l ^ 2 - l + (v 1 / v 0) ^ 2) = 0 := by
  have he := valueNeZero_583 ddImpl l β v hdl hAlgebraMapNeZero hl1Impl hv0Impl hvImpl
  obtain ⟨h0, h1, _⟩ := addIdentity_1095 ddImpl l β v hvImpl
  have ha1Impl := mulEqOne_134 (K := K) hAlgebraMapNeZero hl1Impl
  set r := v 1 / v 0 with hr0
  have hr2Impl : r * v 0 = v 1 := by rw [hr0]; field_simp
  have hr : ddImpl r * v 0 ^ 2 = v 0 * ddImpl (v 1) - v 1 * ddImpl (v 0) := by
    rw [hr0, Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have key : (2 * l * (l - 1) * ddImpl r + ddImpl l * (l ^ 2 - l + r ^ 2)) * v 0 ^ 2 = 0 := by
    linear_combination 2 * l * (l - 1) * hr + ddImpl l * (r * v 0 + v 1) * hr2Impl
      + 2 * l * (l - 1) * v 0 * h1 - 2 * l * (l - 1) * v 1 * h0 - ddImpl l * hq
      + ddImpl l * (v 0 * v 2 - 2 * v 1 ^ 2) * ha1Impl
  rcases mul_eq_zero.mp key with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) he

theorem charZeroCharZeroOfInjectiveAlgebra_20 (hM2 : AlgebraicNumbersIsCMCondition) (hR : CharZeroDerivationCondition_30) : M3Impl := by
  intro zilberPinkHeightsIdentity K _ _ _ _ s ddImpl l hS n hn hdetImpl
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap zilberPinkHeightsIdentity K).injective
  rw [detIdentity_70] at hdetImpl
  obtain ⟨v, hv0Impl, β, hvImpl⟩ := existsColIdentityMIdentity ddImpl l n hn hdetImpl
  by_cases hq : v 1 * v 1 - v 0 * v 2 = 0
  · obtain ⟨htrImpl, hfin, hdl, hAlgebraMapNeZero, hl1Impl⟩ := hS
    exact hR zilberPinkHeightsIdentity K s ddImpl l ⟨htrImpl, hfin, hdl, hAlgebraMapNeZero, hl1Impl⟩ (v 1 / v 0)
      (powEqZero_36 ddImpl l β v hdl hAlgebraMapNeZero hl1Impl hv0Impl hvImpl hq)
  · exact charZeroCharZeroOfInjectiveAlgebra_44 hM2 zilberPinkHeightsIdentity K s ddImpl l hS β v hv0Impl hvImpl hq

end Main

end

end IsogenyEstimates.M.FalseMainTheory
