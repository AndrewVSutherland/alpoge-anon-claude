module
public import P.EllipticGaloisImages.NonSplitCartan.NotZModCondition

@[expose] public section

namespace Corollaries.LargeModPImage

open Matrix Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private noncomputable def polynomialZMod_3 (d : ZMod p) : ℕ → Polynomial (ZMod p) × Polynomial (ZMod p)
  | 0 => (1, 0)
  | k + 1 => (X * (polynomialZMod_3 d k).1 + C d * (polynomialZMod_3 d k).2, (polynomialZMod_3 d k).1 + X * (polynomialZMod_3 d k).2)

private theorem matrixEqPolynomialZMod (hJImpl : TraceZModCondition J) (k : ℕ) (t : ZMod p) :
    (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k =
      (polynomialZMod_3 (-J.det) k).1.eval t • 1 + (polynomialZMod_3 (-J.det) k).2.eval t • J := by
  induction k with
  | zero => simp [polynomialZMod_3]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [polynomialZMod_3, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      TraceZModCondition.mulEqDet_2 hJImpl, smul_smul, eval_add, eval_mul, eval_X, eval_C]
    module

private theorem polynomialZModIdentity (d : ZMod p) (k : ℕ) :
    (polynomialZMod_3 d k).1.natDegree ≤ k ∧ (polynomialZMod_3 d k).1.coeff k = 1 ∧
      (polynomialZMod_3 d k).2.natDegree ≤ k - 1 ∧ (polynomialZMod_3 d k).2.coeff (k - 1) = k := by
  induction k with
  | zero => simp [polynomialZMod_3]
  | succ k ih =>
    obtain ⟨hP, hPc, hQ, hQc⟩ := ih
    rcases k with _ | m
    · simp [polynomialZMod_3]
    · have hX : ∀ f : Polynomial (ZMod p), (X * f).natDegree ≤ f.natDegree + 1 := fun f =>
        (natDegree_mul_le).trans (by have := natDegree_X_le (R := ZMod p); omega)
      simp only [Nat.add_sub_cancel] at hQ hQc ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact natDegree_add_le_of_degree_le ((hX _).trans (by omega))
          ((natDegree_C_mul_le _ _).trans (by omega))
      · rw [polynomialZMod_3, coeff_add, coeff_X_mul, hPc, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero]
      · exact natDegree_add_le_of_degree_le hP ((hX _).trans (by omega))
      · rw [polynomialZMod_3, coeff_add, coeff_X_mul, hPc, hQc]
        push_cast
        ring

theorem TraceZModCondition.natDegreeEqZMod (hJImpl : TraceZModCondition J) (k : ℕ) :
    ∃ P Q : Polynomial (ZMod p), Q.natDegree ≤ k - 1 ∧ Q.coeff (k - 1) = k ∧
      ∀ t : ZMod p, (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k = P.eval t • 1 + Q.eval t • J :=
  ⟨_, _, (polynomialZModIdentity _ k).2.2.1, (polynomialZModIdentity _ k).2.2.2, matrixEqPolynomialZMod hJImpl k⟩

end Corollaries.LargeModPImage
