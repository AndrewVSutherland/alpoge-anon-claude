import P.VojtaSharpForm.GermDepthBounds.SizeDepthCondition

noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open Arithmetic.V.SharpForm

namespace GermDepthCondition_2

theorem dimBound_30 (A k : ℕ) (hk : k ≤ 6) : 1 + dimInProof A 1 + dimInProof A k ≤ dimInProof A 9 := by
  unfold dimInProof
  have hB : 2 ≤ 1000 * (A + 1) := by omega
  generalize 1000 * (A + 1) = B at hB ⊢
  have h1 : B ^ 1 ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hk' : B ^ k ≤ B ^ 6 := Nat.pow_le_pow_right (by omega) hk
  have h3 : 2 ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  have h6Impl : 1 ≤ B ^ 6 := Nat.one_le_pow _ _ (by omega)
  have h9Impl : B ^ 9 = B ^ 6 * B ^ 3 := by ring
  have hLogIdentity_84 : B ^ 6 * 2 ^ 3 ≤ B ^ 6 * B ^ 3 := Nat.mul_le_mul_left _ h3
  omega

theorem dimBound_22 (A k L m : ℕ) (hk : k ≤ 6) (hL : 0 < L) (hm : 0 < m) :
    L + dimInProof A 1 + dimInProof A k ≤ dimInProof A 9 * m * L := by
  have hc := dimBound_30 A k hk
  calc L + dimInProof A 1 + dimInProof A k ≤ (1 + dimInProof A 1 + dimInProof A k) * L := by nlinarith
    _ ≤ dimInProof A 9 * L := Nat.mul_le_mul_right _ hc
    _ ≤ dimInProof A 9 * m * L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right    _ hm)

end GermDepthCondition_2

open GermDepthCondition_2 in
theorem depthFinInf : GermDepthCondition_2 := by
  intro hR hM 𝒢 a β X L J _ hD
  have hTypeInProof_9 := (hR ℚ 𝒢 (arithmeticExplicitInequalities_2 a β) X L).2.2.2.2.2.2 (depth a β * L) J hD
  obtain ⟨hs, hCoeffMemL, hL, -⟩ := hD
  have hm : 0 < finInf (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) :=
    ((hM.1 (a ^ 2 + 1) (a ^ 2 + 1) (arithmeticExplicitInequalities_2 a β) (arithmeticExplicitInequalities_2 a β) le_rfl le_rfl).2.2.2.2).1
  obtain ⟨-, pNat_3, -⟩ := hTypeInProof_9.2 (arithmeticExplicitInequalities_2 a β) (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1) 0 hs (by omega) (by omega)
  have hk (k : ℕ) (hk : k ≤ 6) : L + dimInProof (arithmeticExplicitInequalities_2 a β) 1 + dimInProof (arithmeticExplicitInequalities_2 a β) k ≤ depth a β * L := by
    unfold depth
    exact dimBound_22 _ k L _ hk hL hm
  exact ⟨pNat_3 6 (hk 6 le_rfl), pNat_3 2 (hk 2 (by norm_num))⟩

end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
