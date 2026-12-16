module
public import P.DiophantineApplications.SphereLatticePoints.NcardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

open Classical in
private theorem sumBound_248 {β : Type*} (T : Finset β) (P : β → β → Prop) (u : β → ℝ)
    (hu : ∀ x, 0 ≤ u x) (K : ℝ) (h : ∀ x ∈ T, ((T.filter (P x)).card : ℝ) ≤ K) :
    ∑ x ∈ T, ∑ y ∈ T, (if P x y then u x else 0) ≤ K * ∑ x ∈ T, u x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h x hx) (hu x)

private theorem sumEqPow_15 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) :
    ∑ x ∈ piFinsetIcc_2 d n ×ˢ piFinsetIcc_2 d n, ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2 = arithmeticInProof_42 d n a ^ 2 := by
  rw [Finset.sum_product, arithmeticInProof_42, sq (∑ x ∈ piFinsetIcc_2 d n, ‖a x‖ ^ 2), Finset.sum_mul_sum]

open Classical in
private theorem submoduleEqFilter (d n : ℕ) (Q : (Fin d → ℤ) × (Fin d → ℤ) → Prop) :
    {submoduleInProof_2 : (Fin d → ℤ) × (Fin d → ℤ) | submoduleInProof_2.1 ∈ piFinsetIcc_2 d n ∧ submoduleInProof_2.2 ∈ piFinsetIcc_2 d n ∧ Q submoduleInProof_2}.ncard =
      ((piFinsetIcc_2 d n ×ˢ piFinsetIcc_2 d n).filter Q).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext submoduleInProof_2
  simp [Finset.mem_product, and_assoc]

open Classical in
private theorem sumIdentity_760 (d n : ℕ)
    (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (a : (Fin d → ℤ) → ℂ) :
    arithmeticInProof_49 d n R a = ∑ x ∈ piFinsetIcc_2 d n ×ˢ piFinsetIcc_2 d n, ∑ y ∈ piFinsetIcc_2 d n ×ˢ piFinsetIcc_2 d n,
      (if R x.1 x.2 y.1 y.2 then ‖a x.1‖ * ‖a x.2‖ * ‖a y.1‖ * ‖a y.2‖ else 0) := by
  simp only [arithmeticInProof_49, Finset.sum_product]

theorem detEqMatrix_2 : MatrixCastAddCondition := by
  classical
  intro d n R K a h₁ h₂
  set T := piFinsetIcc_2 d n ×ˢ piFinsetIcc_2 d n
  set u : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun x => ‖a x.1‖ ^ 2 * ‖a x.2‖ ^ 2
  have hu : ∀ x, 0 ≤ u x := fun x => by positivity
  have hsum : ∑ x ∈ T, u x = arithmeticInProof_42 d n a ^ 2 := sumEqPow_15 d n a
  have hOneBound_24 : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u x else 0) ≤ K * arithmeticInProof_42 d n a ^ 2 := by
    rw [← hsum]
    refine sumBound_248 T (fun x y => R x.1 x.2 y.1 y.2) u hu K fun x hx => ?_
    rw [Finset.mem_product] at hx
    have hx' := h₁ x.1 hx.1 x.2 hx.2
    simpa only [submoduleEqFilter] using hx'
  have hOneBound_31 : ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u y else 0) ≤ K * arithmeticInProof_42 d n a ^ 2 := by
    rw [Finset.sum_comm, ← hsum]
    refine sumBound_248 T (fun y x => R x.1 x.2 y.1 y.2) u hu K fun y hy => ?_
    rw [Finset.mem_product] at hy
    have hy' := h₂ y.1 hy.1 y.2 hy.2
    simpa only [submoduleEqFilter] using hy'
  rw [sumIdentity_760]
  calc ∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then ‖a x.1‖ * ‖a x.2‖ * ‖a y.1‖ * ‖a y.2‖ else 0)
      ≤ ∑ x ∈ T, ∑ y ∈ T, (2⁻¹ * (if R x.1 x.2 y.1 y.2 then u x else 0) +
          2⁻¹ * (if R x.1 x.2 y.1 y.2 then u y else 0)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · nlinarith [two_mul_le_add_sq (‖a x.1‖ * ‖a x.2‖) (‖a y.1‖ * ‖a y.2‖)]
        · simp
    _ = 2⁻¹ * (∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u x else 0)) +
          2⁻¹ * (∑ x ∈ T, ∑ y ∈ T, (if R x.1 x.2 y.1 y.2 then u y else 0)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2⁻¹ * (K * arithmeticInProof_42 d n a ^ 2) + 2⁻¹ * (K * arithmeticInProof_42 d n a ^ 2) := by gcongr
    _ = K * arithmeticInProof_42 d n a ^ 2 := by ring

end Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3
