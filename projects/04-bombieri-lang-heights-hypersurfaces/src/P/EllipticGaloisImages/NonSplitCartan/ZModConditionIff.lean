module
public import P.EllipticGaloisImages.NonSplitCartan.NotZModCondition

@[expose] public section

namespace Corollaries.LargeModPImage

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private theorem zModConditionIff_2 {c : ZMod p} (hc : c ≠ 0) (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ZModCondition_3 (c • A) ↔ ZModCondition_3 A := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨c⁻¹ * e, ?_⟩
    rw [← smul_smul, ← he, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · rintro ⟨e, he⟩
    exact ⟨c * e, by rw [he, smul_smul]⟩

private theorem zModNeZero_14 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

theorem TraceZModCondition.detDistinct_9 (hJImpl : TraceZModCondition J) (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) :
    ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det ≠ 0 ∧ ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).trace ≠ 0 ∧
      ¬ ZModCondition_3 ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J) := by
  have htrImpl : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hJImpl.1
  have hd : -J.det ≠ 0 := neg_ne_zero.mpr (TraceZModCondition.matrixNeZero_4 hJImpl)
  have hsq : -J.det - t ^ 2 ≠ 0 := sub_ne_zero.mpr (TraceZModCondition.powNeDet hJImpl t).symm
  refine ⟨?_, ?_, ?_⟩
  · have e : ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).det = -J.det * (-J.det - t ^ 2) := by
      simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero, zero_add]
      linear_combination (-(J 0 0 * J 1 1 - J 0 1 * J 1 0) * t) * htrImpl
    rw [e]
    exact mul_ne_zero hd hsq
  · have e : ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J).trace = 2 * -J.det := by
      simp only [Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      linear_combination t * htrImpl
    rw [e]
    exact mul_ne_zero (zModNeZero_14 hp) hd
  · rintro ⟨c, hc⟩
    apply TraceZModCondition.notZModCondition hJImpl hp
    refine (zModConditionIff_2 ht J).mp ⟨c - -J.det, ?_⟩
    rw [sub_smul, ← hc]
    abel_nf

theorem TraceZModCondition.matrixEqZero_127 (hJImpl : TraceZModCondition J) {x y : ZMod p} (hy : y ≠ 0) :
    ((x • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + y • J).adjugate * ((-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + (x / y) • J)).trace = 0 := by
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using hJImpl.1
  have hu : y * (x / y) = x := by field_simp
  simp only [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero, zero_add,
    Matrix.det_fin_two]
  linear_combination (x * (x / y) + y * (J 0 1 * J 1 0 - J 0 0 * J 1 1)) * ht
    - 2 * (J 0 1 * J 1 0 - J 0 0 * J 1 1) * hu

theorem TraceZModCondition.zModConditionIff {x y : ZMod p} (hy : y ≠ 0) (k : ℕ) :
    ZModCondition_3 ((x • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + y • J) ^ k) ↔ ZModCondition_3 (((x / y) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k) := by
  have e : x • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + y • J = y • ((x / y) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ x hy]
  rw [e, smul_pow]
  exact zModConditionIff_2 (pow_ne_zero k hy) _

end Corollaries.LargeModPImage
