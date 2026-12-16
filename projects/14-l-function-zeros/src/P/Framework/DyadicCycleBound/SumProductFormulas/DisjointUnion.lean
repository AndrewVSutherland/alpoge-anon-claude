module
public import P.Framework.DyadicCycleBound.SumProductFormulas.GetLeftBind

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section

namespace LocPosCondition
variable {𝓛 : MatrixSubmoduleSrcData} {N q s : ℕ}

def CardSubmoduleCondition (𝓛 : MatrixSubmoduleSrcData) (N : ℕ) : Prop :=
  card 𝓛.matrixSubmodule_2 * (card 𝓛.Ls + card 𝓛.submoduleInProof_25) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10 + 1) ≤ N

private lemma cbImpl (n : ℕ) : card (zMod n) = 2 ^ n := by
  simp [zMod]

namespace CardSubmoduleCondition
variable (h : CardSubmoduleCondition 𝓛 N)
include h
lemma cardLeN : card (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) + card (ElimInrCondition_2 𝓛) ≤ N := by
  simp only [CardSubmoduleCondition, ElimInrCondition_2, MatrixSubmoduleSrcData.matrixSubmodule_2, Fintype.card_prod, Fintype.card_fin, cbImpl, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma cardLeMul : card 𝓛.matrixInProof_2 + 1 ≤ 2 * N := by
  simp only [CardSubmoduleCondition, MatrixSubmoduleSrcData.matrixSubmodule_2, MatrixSubmoduleSrcData.matrixInProof_2, MatrixSubmoduleSrcData.matrixSubmodule, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, cbImpl] at h ⊢
  ring_nf at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma cardLeN_3 : card 𝓛.matrixSubmodule_2 * card 𝓛.Ls ≤ N := by
  simp only [CardSubmoduleCondition, MatrixSubmoduleSrcData.matrixSubmodule_2, Fintype.card_prod, Fintype.card_fin, cbImpl, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma existsMatrixDiagonal : 2 ^ 𝓛.T ≤ N := by
  simp only [CardSubmoduleCondition, MatrixSubmoduleSrcData.matrixSubmodule_2, Fintype.card_prod, Fintype.card_fin, cbImpl, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega

variable {subgroupInProof : Type} [Fintype subgroupInProof]
lemma cardLeMul_2 (h3 : card subgroupInProof + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.matrixSubmodule_2 * card (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit)) ≤ N * q := by
  have hx : card (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit)) ≤ (card 𝓛.Ls + card 𝓛.submoduleInProof_25) * q := by
    simp only [MatrixSubmoduleSrcData.submoduleSubmonoidEnd, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_option, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_left (card 𝓛.submoduleInProof_25) h3]
  have : card 𝓛.matrixSubmodule_2 * (card 𝓛.Ls + card 𝓛.submoduleInProof_25) ≤ N := le_trans (Nat.le_add_right _ _) h
  calc _ ≤ card 𝓛.matrixSubmodule_2 * ((card 𝓛.Ls + card 𝓛.submoduleInProof_25) * q) := Nat.mul_le_mul_left _ hx
    _ ≤ N * q := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ this
lemma cardLeMul_9 (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) × Option 𝓛.submoduleSubmonoidEnd) ≤ N * q := by
  rw [Fintype.card_prod (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) (Option 𝓛.submoduleSubmonoidEnd), Fintype.card_option]
  have := cardLeN h
  calc card (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) * (card 𝓛.submoduleSubmonoidEnd + 1) ≤ card (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) * q :=
        Nat.mul_le_mul_left _ (by simp only [MatrixSubmoduleSrcData.submoduleSubmonoidEnd, Fintype.card_sum, Fintype.card_fin]; omega)
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma framePre (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.matrixInProof_2 × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod 𝓛.matrixInProof_2 (Option (Fin 𝓛.b)), Fintype.card_option, Fintype.card_fin]
  have := cardLeMul h
  calc card 𝓛.matrixInProof_2 * (𝓛.b + 1) ≤ card 𝓛.matrixInProof_2 * q := Nat.mul_le_mul_left _ h3
    _ ≤ (2 * N) * q := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (N * q) := by ring
lemma maximalIdealEqLog (h3 : card subgroupInProof + 1 ≤ q) : card (Fin (card (ElimInrCondition_2 𝓛)) × Option subgroupInProof) ≤ N * q := by
  rw [Fintype.card_prod (Fin (card (ElimInrCondition_2 𝓛))) (Option subgroupInProof), Fintype.card_option, Fintype.card_fin]
  have := cardLeN h
  calc card (ElimInrCondition_2 𝓛) * (card subgroupInProof + 1) ≤ card (ElimInrCondition_2 𝓛) * q := Nat.mul_le_mul_left _ h3
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma cardLeMul_7 (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (zMod 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × Option 𝓛.submoduleSubmonoidEnd) ⊕
      (𝓛.matrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixInProof_10) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (zMod 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × Option 𝓛.submoduleSubmonoidEnd) ⊕
      (𝓛.matrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixInProof_10) × Option (Fin 𝓛.b))) = card 𝓛.matrixSubmodule_2 * card 𝓛.Ls + card ((𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) × Option 𝓛.submoduleSubmonoidEnd) +
      card (𝓛.matrixInProof_2 × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by
    simp only [MatrixSubmoduleSrcData.matrixSubmodule_2, MatrixSubmoduleSrcData.matrixInProof_2, MatrixSubmoduleSrcData.matrixSubmodule, MatrixSubmoduleSrcData.submoduleSubmonoidEnd, Fintype.card_prod, Fintype.card_sum, Fintype.card_option,
      Fintype.card_fin, Fintype.card_bool, cbImpl]
    ring
  have := cardLeN_3 h
  have := cardLeMul_9 h (q := q) (by omega)
  have := framePre h (q := q) (by omega)
  have := existsMatrixDiagonal h
  have : N ≤ N * q := Nat.le_mul_of_pos_right _ (by omega)
  omega
lemma disjointUnionImpl (h3 : card subgroupInProof + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.matrixSubmodule_2 × (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (ElimInrCondition_2 𝓛)) × Option subgroupInProof) ⊕
      (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) × Option 𝓛.submoduleSubmonoidEnd) ⊕ 𝓛.matrixInProof_2 × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (zMod 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × Option 𝓛.submoduleSubmonoidEnd) ⊕
        (𝓛.matrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixInProof_10) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have e : card ((((𝓛.matrixSubmodule_2 × (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (ElimInrCondition_2 𝓛)) × Option subgroupInProof) ⊕
      (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) × Option 𝓛.submoduleSubmonoidEnd) ⊕ 𝓛.matrixInProof_2 × Option (Fin 𝓛.b)) = card 𝓛.matrixSubmodule_2 * card (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit)) + 1 +
      card (Fin (card (ElimInrCondition_2 𝓛)) × Option subgroupInProof) + card ((𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) × Option 𝓛.submoduleSubmonoidEnd) +
      card (𝓛.matrixInProof_2 × Option (Fin 𝓛.b)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  have e4 : 3 * N * q ^ 4 = 3 * (N * q ^ 4) := by ring
  rw [e, e4, Fintype.card_empty, pow_zero]
  have := cardLeMul_2 h (q := q) (subgroupInProof := subgroupInProof) (by omega)
  have := maximalIdealEqLog h (q := q) (subgroupInProof := subgroupInProof) (by omega)
  have := cardLeMul_9 h (q := q) (by omega)
  have := framePre h (q := q) (by omega)
  have := cardLeMul_7 h (q := q) (by omega)
  have hq : 2 ≤ q := by omega
  have k1Impl : N * q ≤ N * q ^ 4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) q)
  have k2Impl : 20 * (N * q ^ 4) ≤ N * q ^ 100 :=
    calc 20 * (N * q ^ 4) = N * (20 * q ^ 4) := by ring
      _ ≤ N * (q ^ 96 * q ^ 4) := by gcongr; exact le_trans (by norm_num) (Nat.pow_le_pow_left hq 96)
      _ = N * q ^ 100 := by ring
  have k3 : 100 ≤ N * q :=
    le_trans (by omega) (Nat.le_mul_of_pos_left q (le_trans Nat.one_le_two_pow (existsMatrixDiagonal h)))
  omega
end CardSubmoduleCondition

end LocPosCondition
end
end ArithmeticProofFramework.DyadicCycleBound
