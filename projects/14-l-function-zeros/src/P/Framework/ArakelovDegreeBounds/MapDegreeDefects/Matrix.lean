module

public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius

@[expose] public section

namespace ArithmeticProofFramework.BinaryForms
variable {A : Type} [CommRing A]

theorem supportMonomialEqSucc {κ : Type} (α β : A) {e : ℕ} (t : Matrix κ (Fin (e + 1)) A) (j : κ)
    (i : Fin e) :
    (t * linearMulMatrix α β e) j i = t j i.succ * α + t j i.castSucc * β := by
  have (k : Fin (e + 1)) : (k : ℕ) = i ↔ k = i.castSucc := by simp [Fin.ext_iff]
  simp [Matrix.mul_apply, linearMulMatrix, mul_add, Finset.sum_add_distrib, ← Fin.val_succ, Fin.val_inj,
    this]

def matrixInProof_290 (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (j : ℕ) < m then (-β) ^ (m - j - 1 : ℕ) * α ^ (e - (m - j) : ℕ) else 0

def matrixInProof_296 (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (m : ℕ) ≤ j then (-α) ^ (j - m : ℕ) * β ^ (e - 1 - (j - m) : ℕ) else 0

theorem matrixEqPow_6 (α β : A) (e : ℕ) : matrixInProof_290 α β e * linearMulMatrix α β e = α ^ e • 1 := by
  ext j i
  simp only [supportMonomialEqSucc, Matrix.smul_apply, Matrix.one_apply, matrixInProof_290, Fin.val_succ,
    Fin.val_castSucc, smul_eq_mul, Fin.ext_iff]
  have := i.2
  generalize (j : ℕ) = a, (i : ℕ) = b at *
  rcases lt_trichotomy a b with h | rfl | h
  · rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right h.ne,
      show b + 1 - a - 1 = b - a - 1 + 1 by omega,
      show e - (b - a) = e - (b + 1 - a) + 1 by omega]
    ring
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt this
    simp [pow_succ]
  · simp [show ¬a < b + 1 by omega, h.ne', h.le.not_gt]

theorem matrixEqPow_3 (α β : A) (e : ℕ) : matrixInProof_296 α β e * linearMulMatrix α β e = β ^ e • 1 := by
  ext j i
  simp only [supportMonomialEqSucc, Matrix.smul_apply, Matrix.one_apply, matrixInProof_296, Fin.val_succ,
    Fin.val_castSucc, smul_eq_mul, Fin.ext_iff]
  have := j.2
  generalize (j : ℕ) = a, (i : ℕ) = b at *
  rcases lt_trichotomy a b with h | rfl | h
  · simp [show ¬b + 1 ≤ a by omega, h.ne, h.not_ge]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt this
    simp [pow_succ]
  · rw [ite_eq_left (show b + 1 ≤ a from h), ite_eq_left h.le, ite_eq_right h.ne',
      show a - b = a - (b + 1) + 1 by omega,
      show e - 1 - (a - (b + 1)) = e - 1 - (a - (b + 1) + 1) + 1 by omega]
    ring

theorem matrixEqOne_15 {α β : A} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) A, s * linearMulMatrix α β e = 1 := by
  obtain ⟨u, v, huv⟩ := h.pow (m := e) (n := e)
  refine ⟨u • matrixInProof_290 α β e + v • matrixInProof_296 α β e, ?_⟩
  simp [Matrix.add_mul, matrixEqPow_6, matrixEqPow_3, smul_smul, ← add_smul, huv]

end ArithmeticProofFramework.BinaryForms
