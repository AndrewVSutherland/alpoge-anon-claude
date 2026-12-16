module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition4

public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries Matrix
open scoped MatrixGroups

namespace PrimeMatrixCondition_22

variable {p : ℕ} [Fact p.Prime]

theorem powEqWeierstrassP {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ zMod_21 J) : ∃ s : ZMod p, s * s = 1 ∧ g.1 * J = s • (J * g.1) := by
  simp only [zMod_21, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exact ⟨1, one_mul 1, by rw [h, one_smul]⟩
  · exact ⟨-1, by ring, by rw [h, neg_smul, one_smul]⟩

theorem adjugateIdentity_13 {J A : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p} (hs : s * s = 1)
    (hA : A.det = 1) (h : A * J = s • (J * A)) : A.adjugate * J = s • (J * A.adjugate) := by
  have h1 : A.adjugate * A = 1 := by rw [adjugate_mul, hA, one_smul]
  have h2 : A * A.adjugate = 1 := by rw [mul_adjugate, hA, one_smul]
  have hJA : J * A = s • (A * J) := by rw [h, smul_smul, hs, one_smul]
  calc A.adjugate * J = A.adjugate * (J * A) * A.adjugate := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
    _ = s • (J * A.adjugate) := by
        rw [hJA, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem adjugateIdentity_12 {J A B : Matrix (Fin 2) (Fin 2) (ZMod p)} {s s' : ZMod p}
    (hs : s * s = 1) (hA : A.det = 1) (dependsOnInProof_17 : A * J = s • (J * A)) (hBLeSubmoduleSystem : B * J = s' • (J * B)) :
    A.adjugate * B * J = (s * s') • (J * (A.adjugate * B)) := by
  rw [Matrix.mul_assoc, hBLeSubmoduleSystem, Matrix.mul_smul, ← Matrix.mul_assoc, adjugateIdentity_13 hs hA dependsOnInProof_17,
    Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm s' s]

theorem valueEqZero_1235 (hp : p ≠ 2) {J H : Matrix (Fin 2) (Fin 2) (ZMod p)} {σ : ZMod p}
    (hσ : σ * σ = 1) (htrImpl : J.trace = 0) (hdetImpl : J.det ≠ 0) (mulIdentity_22 : H 0 0 = 1) (subNeZero : H 1 0 = 0)
    (e11 : H 1 1 = 1) (hHJ : H * J = σ • (J * H)) : H 0 1 = 0 := by
  have two : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)
  rw [trace_fin_two] at htrImpl
  rw [det_fin_two] at hdetImpl
  have hAdjugate_5 := congrFun (congrFun hHJ 0) 0
  have hAdjugate_6 := congrFun (congrFun hHJ 0) 1
  have hAdjugate := congrFun (congrFun hHJ 1) 0
  simp only [mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, mulIdentity_22, subNeZero, e11] at hAdjugate_5 hAdjugate_6 hAdjugate
  by_contra ht
  apply hdetImpl
  rcases mul_self_eq_one_iff.mp hσ with rfl | rfl
  · have hc : J 1 0 = 0 := by
      have : H 0 1 * J 1 0 = 0 := by linear_combination hAdjugate_5
      exact (mul_eq_zero.mp this).resolve_left ht
    have ha : J 0 0 = 0 := by
      have : (2 * H 0 1) * J 0 0 = 0 := by linear_combination -hAdjugate_6 + H 0 1 * htrImpl
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two ht)
    rw [ha, hc]; ring
  · have hc : J 1 0 = 0 := by
      have : 2 * J 1 0 = 0 := by linear_combination hAdjugate
      exact (mul_eq_zero.mp this).resolve_left two
    have ha : J 0 0 = 0 := by
      have : 2 * J 0 0 = 0 := by linear_combination hAdjugate_5 - H 0 1 * hc
      exact (mul_eq_zero.mp this).resolve_left two
    rw [ha, hc]; ring

end PrimeMatrixCondition_22

open PrimeMatrixCondition_22 in
theorem hgHs : PrimeMatrixCondition_22 := by
  intro p _ hp J htrImpl hdetImpl g hg g' hg' h00Impl h10Impl
  obtain ⟨s, hs, hgJ⟩ := powEqWeierstrassP hg
  obtain ⟨s', hs', hMulIdentity_109⟩ := powEqWeierstrassP hg'
  have hA : g.1.det = 1 := g.2
  have hB : g'.1.det = 1 := g'.2
  have hHJ := adjugateIdentity_12 hs hA hgJ hMulIdentity_109
  have hσ : (s * s') * (s * s') = 1 := by linear_combination (s' * s') * hs + hs'
  have hA' := hA
  have hB' := hB
  rw [det_fin_two] at hA' hB'
  have mulIdentity_22 : (g.1.adjugate * g'.1) 0 0 = 1 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination hA' + g.1 0 1 * h10Impl - g.1 1 1 * h00Impl
  have subNeZero : (g.1.adjugate * g'.1) 1 0 = 0 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination g.1 1 0 * h00Impl - g.1 0 0 * h10Impl
  have e11 : (g.1.adjugate * g'.1) 1 1 = 1 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination hB' + g'.1 1 1 * h00Impl - g'.1 0 1 * h10Impl
  have hPermIdentity := valueEqZero_1235 hp hσ htrImpl hdetImpl mulIdentity_22 subNeZero e11 hHJ
  have hH : g.1.adjugate * g'.1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mulIdentity_22, hPermIdentity, subNeZero, e11]
  apply Subtype.ext
  calc g.1 = g.1 * (g.1.adjugate * g'.1) := by rw [hH, Matrix.mul_one]
    _ = g'.1 := by rw [← Matrix.mul_assoc, mul_adjugate, hA, one_smul, Matrix.one_mul]

end Arithmetic.Variants.ModularFormHeights
