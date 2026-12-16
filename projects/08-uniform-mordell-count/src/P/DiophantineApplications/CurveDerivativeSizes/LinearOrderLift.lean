module
public import P.DiophantineApplications.CurveDerivativeSizes.LiftConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Arithmetic.V

private lemma valueEqZero_112 {L F : Type} [Field L] [Field F] (z : PointImpl L F) : z.val 0 = 0 := by
  rw [PointImpl.val, dite_eq_left z.A.zero_mem]
  exact map_zero z.φ

private lemma oneIdentity_101 {L F : Type} [Field L] [Field F] (z : PointImpl L F) : z.val 1 = 1 := by
  rw [PointImpl.val, dite_eq_left z.A.one_mem]
  exact map_one z.φ

private lemma mulIdentity_138 {L F : Type} [Field L] [Field F] (z : PointImpl L F) {a b : L} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [PointImpl.val, PointImpl.val, PointImpl.val, dite_eq_left ha, dite_eq_left hb,
    dite_eq_left (z.A.mul_mem ha hb), ← map_mul]
  rfl

private lemma mulIdentityHaNe {L F : Type} [Field L] [Field F] (z : PointImpl L F) {a : L} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero, valueEqZero_112, inv_zero]
  · have hmul : z.val a * z.val a⁻¹ = 1 := by
      rw [← mulIdentity_138 z ha hi, mul_inv_cancel₀ h0, oneIdentity_101]
    exact eq_inv_of_mul_eq_one_right hmul

theorem linearOrderLift : DerivationPointCondition_2 := by
  intro k L F M _ _ _ _ _ _ D Ξ z a hT hmem hA
  obtain ⟨r, hr, hD⟩ := hT
  let _ : LinearOrder M := LinearOrder.lift' r hr
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Matrix.of_apply, div_eq_mul_inv, div_eq_mul_inv,
      mulIdentity_138 z ((hA i).2.2 i) (hA i).2.1,
      mulIdentityHaNe z (hA i).1 (hA i).2.1]
  · intro s i hlt
    have hzeroImpl : D s (a i) = 0 := (hD i (a i) (hmem i)).2 s hlt
    rw [Matrix.of_apply, hzeroImpl, valueEqZero_112, zero_div]

end Corollaries.Curves
