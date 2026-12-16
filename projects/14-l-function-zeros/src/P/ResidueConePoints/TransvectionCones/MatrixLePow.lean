module

public import P.ResidueConePoints.TransvectionCones.SubmoduleZMod

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.BijectiveChooseEqZeroOfLtTheory.DetOfIsUpperTriangularChooseEqZeroTheory

theorem isUnitMatrix_11 {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (ProjectiveLineCones.matrixInProof_53 r s) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
  · simp [ProjectiveLineCones.matrixInProof_53]
  · intro i l hli
    simp [ProjectiveLineCones.matrixInProof_53, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

theorem matrixIdentity_796 {R : Type*} [CommRing R] (r : ℕ) (v : ℤ) :
    (ProjectiveLineCones.matrixInProof_53 r v).map (Int.cast : ℤ → R) = ProjectiveLineCones.matrixInProof_53 r (v : R) := by
  ext i l
  simp [ProjectiveLineCones.matrixInProof_53]

theorem bijectiveAevalIdentity {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (ProjectiveLineCones.aevalIdentity_6 (r := r) s) := by
  have hs : Function.Surjective (ProjectiveLineCones.matrixInProof_53 r s).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (isUnitMatrix_11 r s)
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem matrixAbsMul (r : ℕ) {v : ℤ} (hvImpl : 1 ≤ v ∧ v ≤ 3) (i l : Fin (r + 1)) :
    |ProjectiveLineCones.matrixInProof_53 r v i l| ≤ 4 ^ r := by
  simp only [ProjectiveLineCones.matrixInProof_53]
  rw [abs_mul, abs_pow, Nat.abs_cast, abs_of_pos (by omega : (0 : ℤ) < v)]
  have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.1 l.2
  by_cases hilImpl : (i : ℕ) ≤ l
  · have hsum : (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) ≤ 4 ^ (l : ℕ) := by
      have h := add_pow (1 : ℤ) 3 (l : ℕ)
      norm_num at h
      rw [h]
      have := Finset.single_le_sum (f := fun m => 3 ^ ((l : ℕ) - m) * (((l : ℕ).choose m : ℕ) : ℤ))
        (s := Finset.range ((l : ℕ) + 1)) (fun m _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hilImpl))
      simpa [mul_comm] using this
    calc (((l : ℕ).choose i : ℕ) : ℤ) * v ^ ((l : ℕ) - i) ≤ (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) := by
          gcongr
          all_goals omega
      _ ≤ 4 ^ (l : ℕ) := hsum
      _ ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) hl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem matrixLePow_32 (r : ℕ) {v : ℤ} (hvImpl : 1 ≤ v ∧ v ≤ 3) (i : Fin (r + 1)) :
    ∑ l, ((|ProjectiveLineCones.matrixInProof_53 r v i l| : ℤ) : ℝ) ≤ (r + 1) * 4 ^ r := by
  calc ∑ l, ((|ProjectiveLineCones.matrixInProof_53 r v i l| : ℤ) : ℝ) ≤ ∑ _l : Fin (r + 1), (4 : ℝ) ^ r :=
        Finset.sum_le_sum fun l _ => by exact_mod_cast matrixAbsMul r hvImpl i l
    _ = (r + 1) * 4 ^ r := by simp

end ArtinLSeries.GaloisConjugateShifts.BijectiveChooseEqZeroOfLtTheory.DetOfIsUpperTriangularChooseEqZeroTheory
