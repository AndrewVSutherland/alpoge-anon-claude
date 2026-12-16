module
public import P.DiophantineApplications.LocalHeightEstimates.ArithmeticFrameCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.NonsingInvApplyNotIsUnitLeibnizDivTheory
open Corollaries.Curves

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {M : Type} [DecidableEq M]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M)

theorem inrIdentity_22 (i : M) (u : K) : P.pd (.inr i) (P.x (.inr i) u) = P.x (.inr i) (𝓑.D u) := by
  rw [P.hEqInProof, if_pos rfl]

theorem inrEqZero_13 {i l : M} (h : l ≠ i) (u : K) : P.pd (.inr i) (P.x (.inr l) u) = 0 := by
  rw [P.hEqInProof, if_neg (by simpa [eq_comm] using h)]

theorem inrEqOne_2 {i l : M} (h : l ≠ i) : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
  rw [map_sub, inrIdentity_22, inrEqZero_13 P h, 𝓑.hOneIdentity, map_one, sub_zero]

theorem inrEqZero_9 {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.CardCarrier) : P.pd (.inr i) (matrixInlIdentity P j a b) = 0 := by
  classical
  set A : Matrix 𝓑.CardCarrier 𝓑.CardCarrier P.L := Matrix.of fun b' c => inlIdentity P (.inr (j c)) b' with hAEqAdd
  have hA : ∀ b' c, P.pd (.inr i) (A b' c) = 0 := fun b' c =>
    inrEqZero_13 P (fun h => hi ⟨c, h⟩) _
  show P.pd (.inr i) (A⁻¹ a b) = 0
  by_cases hdetImpl : IsUnit A.det
  · set TrdegOverCondition : Matrix 𝓑.CardCarrier 𝓑.CardCarrier P.L := Matrix.of fun a b => P.pd (.inr i) (A⁻¹ a b)
    have hDA : TrdegOverCondition * A = 0 := by
      ext a c
      have h1 := congrArg (P.pd (.inr i)) (congrFun (congrFun (Matrix.nonsing_inv_mul A hdetImpl) a) c)
      rw [Matrix.mul_apply, map_sum] at h1
      have h2 : P.pd (.inr i) ((1 : Matrix 𝓑.CardCarrier 𝓑.CardCarrier P.L) a c) = 0 := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      rw [h2] at h1
      simp only [Derivation.leibniz, hA, smul_eq_mul, mul_zero, zero_add] at h1
      rw [Matrix.mul_apply, Matrix.zero_apply, ← h1]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hD : TrdegOverCondition = 0 := by
      rw [← Matrix.mul_one TrdegOverCondition, ← Matrix.mul_nonsing_inv A hdetImpl, ← Matrix.mul_assoc, hDA, Matrix.zero_mul]
    exact congrFun (congrFun hD a) b
  · rw [Matrix.nonsing_inv_apply_not_isUnit A hdetImpl]
    simp

theorem inrEqZero_22 {i l : M} (hi : i ∉ Set.range j) (h : l ≠ i) (a : 𝓑.CardCarrier) :
    P.pd (.inr i) (subalgebraOpensDualNumber P j a l) = 0 := by
  simp only [subalgebraOpensDualNumber, map_sum, Derivation.leibniz, inrEqZero_9 P j hi, inlIdentity, inrEqZero_13 P h, smul_zero, add_zero,
    Finset.sum_const_zero]

theorem inrIdentity_8 {i : M} (hi : i ∉ Set.range j) (a : 𝓑.CardCarrier) :
    P.pd (.inr i) (subalgebraOpensDualNumber P j a i) = ∑ b, matrixInlIdentity P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)) := by
  simp only [subalgebraOpensDualNumber, map_sum, Derivation.leibniz, inrEqZero_9 P j hi, inlIdentity, inrIdentity_22, smul_eq_mul, mul_zero,
    add_zero]

theorem valuationIdentityEqEqn {o i : M} (a₀ a₁ : 𝓑.CardCarrier) (hi : i ∉ Set.range j) (inlInProof_59 : o ≠ i)
    (hValueNeZero_38 : subalgebraOpensDualNumber P j a₀ i ≠ 0) (hValueNeZero_54 : subalgebraOpensDualNumber P j a₀ o ≠ 0) (hValueNeZero_44 : subalgebraOpensDualNumber P j a₁ o ≠ 0) :
    Corollaries.Curves.valuationIdentity_5 P j o a₀ a₁ i = subalgebraOpensDualNumber P j a₀ o / subalgebraOpensDualNumber P j a₁ o *
      (subalgebraOpensDualNumber P j a₀ i * P.pd (.inr i) (subalgebraOpensDualNumber P j a₁ i) -
        subalgebraOpensDualNumber P j a₁ i * P.pd (.inr i) (subalgebraOpensDualNumber P j a₀ i)) / subalgebraOpensDualNumber P j a₀ i ^ 3 := by
  have hr : matrixIdentity_3 P j o a₀ a₁ i =
      subalgebraOpensDualNumber P j a₀ o / subalgebraOpensDualNumber P j a₁ o * (subalgebraOpensDualNumber P j a₁ i / subalgebraOpensDualNumber P j a₀ i) := by
    unfold matrixIdentity_3
    field_simp
  have hc : P.pd (.inr i) (subalgebraOpensDualNumber P j a₀ o / subalgebraOpensDualNumber P j a₁ o) = 0 := by
    rw [Derivation.leibniz_div, inrEqZero_22 P j hi inlInProof_59, inrEqZero_22 P j hi inlInProof_59]
    simp
  unfold Corollaries.Curves.valuationIdentity_5
  rw [hr, Derivation.leibniz, hc, smul_zero, add_zero, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  field_simp

end Arithmetic.CurveFunctionFields.CoeffWeightedHomogeneousComponent.NonsingInvApplyNotIsUnitLeibnizDivTheory
