module
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

noncomputable section

namespace Corollaries

open Polynomial

def factorialInProof_39 (e H : ℕ) : ℕ := (2 * e).factorial * (H + 1) ^ (2 * e + 1)

private lemma resultantFactorial {A B : ℤ[X]} {H : ℕ} (m n : ℕ) (hComputableGt_2 : ∀ i, |A.coeff i| ≤ (H : ℤ))
    (hCoeffBound : ∀ i, |B.coeff i| ≤ (H : ℤ)) :
    |A.resultant B m n| ≤ (((m + n).factorial * H ^ (m + n) : ℕ) : ℤ) := by
  have h := Matrix.det_le (A := A.sylvester B m n) (abv := AbsoluteValue.abs) (x := (H : ℤ)) ?_
  · simpa [resultant, Fintype.card_fin, nsmul_eq_mul] using h
  · intro i j
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j <;>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
        AbsoluteValue.abs_apply] <;> split_ifs <;> simp [hComputableGt_2, hCoeffBound]

private lemma factorialBound_60 {m n e H : ℕ} (hm : m ≤ e) (hn : n ≤ e) :
    (m + n).factorial * H ^ (m + n) ≤ factorialInProof_39 e H := by
  unfold factorialInProof_39
  refine Nat.mul_le_mul (Nat.factorial_le (by omega)) ?_
  calc H ^ (m + n) ≤ (H + 1) ^ (m + n) := Nat.pow_le_pow_left (Nat.le_succ H) _
    _ ≤ (H + 1) ^ (2 * e + 1) := Nat.pow_le_pow_right (Nat.succ_pos H) (by omega)

private lemma hLeFactorial (e H : ℕ) : H ≤ factorialInProof_39 e H := by
  unfold factorialInProof_39
  calc H ≤ (H + 1) ^ (2 * e + 1) := (Nat.le_succ H).trans (Nat.le_self_pow (by omega) _)
    _ ≤ (2 * e).factorial * (H + 1) ^ (2 * e + 1) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

theorem rNeFactorial {A B : ℤ[X]}
    (hcop : IsCoprime (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ))) {e H : ℕ} (hA : A.natDegree ≤ e)
    (hB : B.natDegree ≤ e) (hComputableGt_2 : ∀ i, |A.coeff i| ≤ (H : ℤ)) (hCoeffBound : ∀ i, |B.coeff i| ≤ (H : ℤ)) :
    ∃ (U V : ℤ[X]) (R : ℤ), R ≠ 0 ∧ |R| ≤ (factorialInProof_39 e H : ℤ) ∧ U * A + V * B = Polynomial.C R := by
  have hH : (H : ℤ) ≤ (factorialInProof_39 e H : ℤ) := by exact_mod_cast hLeFactorial e H
  by_cases hdegImpl : A.natDegree = 0 ∧ B.natDegree = 0
  · obtain ⟨hA0Impl, hB0⟩ := hdegImpl
    have eA := eq_C_of_natDegree_eq_zero hA0Impl
    have eB := eq_C_of_natDegree_eq_zero hB0
    by_cases ha : A.coeff 0 = 0
    · have hb : B.coeff 0 ≠ 0 := by
        intro hb
        rw [eA, eB, ha, hb] at hcop
        rw [map_C, map_zero, C_0, isCoprime_zero_left] at hcop
        exact not_isUnit_zero hcop
      exact ⟨0, 1, B.coeff 0, hb, (hCoeffBound 0).trans hH, by rw [zero_mul, one_mul, zero_add]; exact eB⟩
    · exact ⟨1, 0, A.coeff 0, ha, (hComputableGt_2 0).trans hH, by rw [one_mul, zero_mul, add_zero]; exact eA⟩
  · obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant A B le_rfl le_rfl (by tauto)
    refine ⟨p, q, A.resultant B, ?_, ?_, by rw [← hpq]; ring⟩
    · intro h0
      have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
      have := resultant_ne_zero _ _ hcop
      rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, resultant_map_map, h0,
        map_zero] at this
      exact this rfl
    · exact (resultantFactorial _ _ hComputableGt_2 hCoeffBound).trans (by exact_mod_cast factorialBound_60 hA hB)

end Corollaries
