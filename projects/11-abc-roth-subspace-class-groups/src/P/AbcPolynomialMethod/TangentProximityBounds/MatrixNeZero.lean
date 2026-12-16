import Mathlib.LinearAlgebra.Matrix.Adjugate

section

namespace ExplicitBounds.PrimeSubfieldCondition

open Matrix

variable {K : Type} {s : ℕ}

private def matrixInProof_515 (M N : Matrix (Fin s) (Fin s) K) (π : Equiv.Perm (Fin s))
    (k : ℕ) : Matrix (Fin s) (Fin s) K :=
  of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i

private theorem updateColNeZero [Field K] {A M : Matrix (Fin s) (Fin s) K}
    (hA : A.det ≠ 0) (hM : M.det ≠ 0) (k : Fin s) :
    ∃ j, (A.updateCol k fun a => M a j).det ≠ 0 := by
  by_contra! h
  have mulLeAdd : ∀ j, (A.adjugate * M) k j = 0 := fun j => by
    rw [← h j, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [mul_apply, mulVec, dotProduct]
  have := det_eq_zero_of_row_eq_zero k mulLeAdd
  rw [det_mul, det_adjugate] at this
  exact mul_ne_zero (pow_ne_zero _ hA) hM this

private theorem equivNeZero [Field K] {M N : Matrix (Fin s) (Fin s) K}
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∀ k ≤ s, ∃ π : Equiv.Perm (Fin s), ∀ k' ≤ k, (matrixInProof_515 M N π k').det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    refine fun _ => ⟨1, fun k' hk' => ?_⟩
    obtain rfl := Nat.le_zero.mp hk'
    convert hN using 2
    ext a i
    simp [matrixInProof_515]
  | succ k ih =>
    intro hk
    obtain ⟨π, hπ⟩ := ih (by omega)
    obtain ⟨c, hc⟩ : ∃ c : Fin s, (c : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨j, hj⟩ := updateColNeZero (hπ k le_rfl) hM c
    obtain ⟨m, rfl⟩ : ∃ m, π m = j := ⟨π.symm j, π.apply_symm_apply j⟩
    have hmkImpl : k ≤ (m : ℕ) := by
      by_contra! hlt
      have hmcImpl : m ≠ c := fun h => by omega
      refine hj (det_zero_of_column_eq hmcImpl fun a => ?_)
      simp [matrixInProof_515, updateCol_ne hmcImpl, hlt]
    have hValuationIff : ∀ i : Fin s, (i : ℕ) < k → (π * Equiv.swap c m) i = π i := fun i hi => by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    refine ⟨π * Equiv.swap c m, fun k' hk' => ?_⟩
    rcases Nat.lt_or_eq_of_le hk' with hlt | rfl
    · convert hπ k' (by omega) using 2
      ext a i
      simp only [matrixInProof_515, of_apply]
      split_ifs with h
      · rw [hValuationIff i (by omega)]
      · rfl
    · convert hj using 2
      ext a i
      rcases eq_or_ne i c with rfl | hi
      · simp [matrixInProof_515, hc]
      · have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext (h.trans hc.symm))
        by_cases hlt : (i : ℕ) < k
        · simp [matrixInProof_515, updateCol_ne hi, hlt, hlt.le,
            Equiv.swap_apply_of_ne_of_ne hi (show i ≠ m by omega)]
        · simp [matrixInProof_515, updateCol_ne hi, hlt, show ¬ (i : ℕ) ≤ k by omega]

theorem matrixNeZero_46 {K : Type} [Field K] {s : ℕ}
    (M N : Matrix (Fin s) (Fin s) K)
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) : ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ,
      (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0 := by
  obtain ⟨π, hπ⟩ := equivNeZero hM hN s le_rfl
  refine ⟨π, fun k => ?_⟩
  rcases le_or_gt k s with hk | hk
  · exact hπ k hk
  · convert hπ s le_rfl using 2
    ext a i
    simp [matrixInProof_515, lt_trans i.isLt hk]

end ExplicitBounds.PrimeSubfieldCondition
