import P.AbcPolynomialMethod.AbcNullCertificates.MvPolynomialMvPolynomialCondition

namespace Arithmetic.A
open Arithmetic.modularFormCard

theorem submoduleSubgroupEquiv : SubmoduleUnivCondition_2 := by
  intro s l m κ d r hd hr
  obtain ⟨X, hX⟩ : ∃ X, X = submoduleInProof_26 m * (l + s + 1) + subgroupEquiv d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d * r ^ 4 := ⟨_, rfl⟩
  have hA : powEqMul d r s l m κ = 100 * (Q * X) := by rw [powEqMul, hX, hQ]; ring
  have hK : submoduleUniv_3 r s l m = 36 * (r ^ 4 * (submoduleInProof_26 m * (l + s))) := by rw [submoduleUniv_3]; ring
  have hG : κ + 1 ≤ subgroupEquiv d κ (d + 1) := by
    rw [subgroupEquiv]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hGX : subgroupEquiv d κ (d + 1) ≤ X := by rw [hX]; exact Nat.le_add_left _ _
  have hX1 : 1 ≤ X := by omega
  have hr2Impl : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
  have zModCastHom_3 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have matrixInProof_965 : r ^ 4 ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hd
  have hQLeX : Q ≤ Q * X := Nat.le_mul_of_pos_right _ hX1
  have hCoeffEqConstantCoeff : X ≤ Q * X := Nat.le_mul_of_pos_left _ (by omega)
  have hY : submoduleInProof_26 m * (l + s) ≤ X := by
    rw [hX]
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
  have hKQ : r ^ 4 * (submoduleInProof_26 m * (l + s)) ≤ Q * X :=
    le_trans (Nat.mul_le_mul_left _ hY) (Nat.mul_le_mul_right _ matrixInProof_965)
  rw [hA, hK]
  refine ⟨?_, ?_, ?_⟩ <;> omega

end Arithmetic.A
