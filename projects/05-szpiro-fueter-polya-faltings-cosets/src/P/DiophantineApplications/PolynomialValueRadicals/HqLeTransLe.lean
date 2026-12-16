module
public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries5

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

theorem hqLeTransLe {q : ℚ[X]} {e H : ℕ} (hq0Impl : q ≠ 0) (hq : PolynomialCondition_2 q e H)
    (F : Type) [Field F] [NumberField F] (x : F) (hx : aeval x q = 0) : ht x ≤ corollariesInProof_54 e H := by
  have hq' := hq
  obtain ⟨m, hm0, hCastRingHomNeMapZero, -⟩ := hq
  have hH : 1 ≤ H := le_trans hm0 hCastRingHomNeMapZero
  have h1 : PolynomialCondition_2 (1 : ℚ[X]) e H := by
    refine ⟨1, Nat.one_pos, hH, ?_, fun i => ?_⟩
    · simp
    · by_cases hi : i = 0
      · exact ⟨1, by exact_mod_cast hH, by simp [hi]⟩
      · exact ⟨0, by simp, by simp [hi, Polynomial.coeff_one]⟩
  have h := aevalMax (p := q) (q := 1) isCoprime_one_right hq' h1 F x
  have hConstantCoeffEqZero_2 : q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hx
    exact hq0Impl (by rw [eq_C_of_natDegree_eq_zero h0, (map_eq_zero_iff _ (algebraMap ℚ F).injective).1 hx,
      C_0])
  have hFinrankIdentity : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h0 : ht (0 : F) = 0 := by simp [ht, Height.logHeight₁_zero]
  simp only [hx, map_one, div_one, h0, natDegree_one, Nat.zero_le, max_eq_left, zero_sub, abs_neg] at h
  calc ht x ≤ q.natDegree * ht x :=
        le_mul_of_one_le_left hFinrankIdentity (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hConstantCoeffEqZero_2)
    _ ≤ |q.natDegree * ht x| := le_abs_self _
    _ ≤ corollariesInProof_54 e H := h

end Corollaries
