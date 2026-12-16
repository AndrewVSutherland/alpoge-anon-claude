import P.MixedShimuraVarieties.DatumProducts.FromBlocksIdentity

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
open Matrix Complex SiegelModularVarieties

section D
variable {R : Type} {m₁ m₂ n₁ n₂ : ℕ}
def DDImpl [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

variable [Zero R] (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
@[simp] theorem castAddIdentity_5 (i : Fin m₁) (j : Fin n₁) : DDImpl A B (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = A i j := by
  simp [DDImpl]
@[simp] theorem castAddEqZero_2 (i : Fin m₁) (j : Fin n₂) : DDImpl A B (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = 0 := by
  simp [DDImpl]
@[simp] theorem natAddEqZero (i : Fin m₂) (j : Fin n₁) : DDImpl A B (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = 0 := by
  simp [DDImpl]
@[simp] theorem natAddIdentity_6 (i : Fin m₂) (j : Fin n₂) : DDImpl A B (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = B i j := by
  simp [DDImpl]
end D

section castAddInProof_12
variable {R : Type} [CommRing R] {m₁ m₂ n₁ n₂ p₁ p₂ : ℕ}
theorem mEqN_6 {M N : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) R}
    (h1 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.castAdd n₂ j) = N (Fin.castAdd m₂ i) (Fin.castAdd n₂ j))
    (h2 : ∀ i j, M (Fin.castAdd m₂ i) (Fin.natAdd n₁ j) = N (Fin.castAdd m₂ i) (Fin.natAdd n₁ j))
    (h3 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.castAdd n₂ j) = N (Fin.natAdd m₁ i) (Fin.castAdd n₂ j))
    (h4 : ∀ i j, M (Fin.natAdd m₁ i) (Fin.natAdd n₁ j) = N (Fin.natAdd m₁ i) (Fin.natAdd n₁ j)) : M = N := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  exacts [h1 i j, h2 i j, h3 i j, h4 i j]

theorem mulIdentity_585 (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R)
    (A' : Matrix (Fin n₁) (Fin p₁) R) (B' : Matrix (Fin n₂) (Fin p₂) R) :
    DDImpl A B * DDImpl A' B' = DDImpl (A * A') (B * B') := by
  apply mEqN_6 <;> intro i j <;> simp [Matrix.mul_apply, Fin.sum_univ_add]
theorem subIdentity_165 (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    DDImpl A B - DDImpl A' B' = DDImpl (A - A') (B - B') := by
  apply mEqN_6 <;> intro i j <;> simp
theorem addIdentity_490 (A A' : Matrix (Fin m₁) (Fin n₁) R) (B B' : Matrix (Fin m₂) (Fin n₂) R) :
    DDImpl A B + DDImpl A' B' = DDImpl (A + A') (B + B') := by
  apply mEqN_6 <;> intro i j <;> simp
theorem matrixEq_8 (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    -DDImpl A B = DDImpl (-A) (-B) := by
  apply mEqN_6 <;> intro i j <;> simp
theorem matrixEq_7 (c : R) (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    c • DDImpl A B = DDImpl (c • A) (c • B) := by
  apply mEqN_6 <;> intro i j <;> simp
theorem matrixFromBlocksOneEq (A : Matrix (Fin m₁) (Fin n₁) R) (B : Matrix (Fin m₂) (Fin n₂) R) :
    (DDImpl A B)ᵀ = DDImpl Aᵀ Bᵀ := by
  apply mEqN_6 <;> intro i j <;> simp
theorem matrixEqOne_116 : (DDImpl (1 : Matrix (Fin m₁) (Fin m₁) R) (1 : Matrix (Fin m₂) (Fin m₂) R)) = 1 := by
  simp [DDImpl, fromBlocks_one]
theorem castAddEq {S : Type} [CommRing S] (f : R → S) (hf : f 0 = 0) (A : Matrix (Fin m₁) (Fin n₁) R)
    (B : Matrix (Fin m₂) (Fin n₂) R) : (DDImpl A B).map f = DDImpl (A.map f) (B.map f) := by
  apply mEqN_6 <;> intro i j <;> simp [hf]
end castAddInProof_12

section castAddInProof_11
variable {K : Type} [Field K] {m₁ m₂ : ℕ}
theorem matrixInvEqLeftInvEq (A : Matrix (Fin m₁) (Fin m₁) K) (B : Matrix (Fin m₂) (Fin m₂) K) (hA : IsUnit A.det)
    (hB : IsUnit B.det) : (DDImpl A B)⁻¹ = DDImpl A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [mulIdentity_585, Matrix.nonsing_inv_mul _ hA, Matrix.nonsing_inv_mul _ hB, matrixEqOne_116]
end castAddInProof_11

end OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
