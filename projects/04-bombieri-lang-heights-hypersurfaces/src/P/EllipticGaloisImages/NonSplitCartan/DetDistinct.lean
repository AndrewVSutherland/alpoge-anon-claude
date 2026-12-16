module
public import P.EllipticGaloisImages.NonSplitCartan.TraceIdentity

@[expose] public section

namespace Corollaries.LargeModPImage

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma zModNeZero_8 {n : ℕ} (hn : 0 < n) (h : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => absurd (Nat.le_of_dvd hn hd) (by omega)

private lemma zModNeZero_23 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have h := (Fact.out : p.Prime).two_le
  exact_mod_cast zModNeZero_8 (p := p) (n := 2) (by norm_num) (by omega)

private lemma matrixTraceFinTwoEq (hJImpl : TraceZModCondition J) : J 1 1 = -J 0 0 := by
  have h := hJImpl.1
  rw [Matrix.trace_fin_two] at h
  linear_combination h

private lemma mulNeZero_11 (hJImpl : TraceZModCondition J) : J 0 1 * J 1 0 ≠ 0 := by
  intro h0
  apply hJImpl.2 (J 0 0)
  rw [Matrix.det_fin_two, matrixTraceFinTwoEq hJImpl]
  linear_combination -h0

private lemma matrixEqZero_170 : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 :=
  Matrix.one_apply_ne (by decide)

private lemma matrixEqZero_177 : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 :=
  Matrix.one_apply_ne (by decide)

theorem TraceZModCondition.detNeTrace (hJImpl : TraceZModCondition J) (hp : p ≠ 2) :
    (1 + J).det ≠ 0 ∧ (1 + J).trace ≠ 0 ∧ ¬ ZModCondition_3 (1 + J) := by
  have h11Impl := matrixTraceFinTwoEq hJImpl
  refine ⟨?_, ?_, ?_⟩
  · have e : (1 + J).det = 1 ^ 2 + J.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, matrixEqZero_170, matrixEqZero_177, h11Impl]
      ring
    rw [e]
    exact hJImpl.2 1
  · have e : (1 + J).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, h11Impl]
      ring
    rw [e]
    exact zModNeZero_23 hp
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, matrixEqZero_170, smul_eq_mul, mul_zero,
      zero_add] at e
    exact mulNeZero_11 hJImpl (by rw [e, zero_mul])

theorem TraceZModCondition.adjugateEqZero_2 (hJImpl : TraceZModCondition J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : (α.adjugate * (1 + J)).trace = 0 := by
  have h11Impl := matrixTraceFinTwoEq hJImpl
  have mulIdentity_22 := congrFun (congrFun h 0) 0
  have hPermIdentity := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, h11Impl] at mulIdentity_22 hPermIdentity
  have htrImpl : α 0 0 + α 1 1 = 0 := by
    have e : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination hPermIdentity
    exact (mul_eq_zero.1 e).resolve_left (left_ne_zero_of_mul (mulNeZero_11 hJImpl))
  rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply_eq,
    matrixEqZero_170, matrixEqZero_177, h11Impl, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination (1 + J 0 0) * htrImpl - mulIdentity_22

private lemma detDistinct_12 (hJImpl : TraceZModCondition J) (h2 : (2 : ZMod p) ≠ 0) (t : ZMod p)
    (ht : t ≠ 0) (h1 : 1 + t ^ 2 * (J 0 1 * J 1 0) ≠ 0) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ ZModCondition_3 (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have h11Impl := matrixTraceFinTwoEq hJImpl
  have hbc := mulNeZero_11 hJImpl
  refine ⟨!![0, t * J 0 1; -(t * J 1 0), 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (!![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two_of]
      ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 ht) hbc
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h11Impl] <;> ring
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        1 + t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two]
      simp
      ring
    rw [e]
    exact h1
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp
      norm_num
    rw [e]
    exact h2
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    have e1 : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = t * J 0 1 := by
      simp
    have e2 : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) 0 1 = 0 := by
      simp
    rw [e1, e2] at e
    exact mul_ne_zero ht (left_ne_zero_of_mul hbc) e
  · intro y
    rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, h11Impl]
    ring

theorem TraceZModCondition.detDistinct_5 (hJImpl : TraceZModCondition J) (hp : 5 ≤ p) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ ZModCondition_3 (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := zModNeZero_23 (by omega)
  by_cases h1 : 1 + J 0 1 * J 1 0 = 0
  · refine detDistinct_12 hJImpl h2 2 h2 ?_
    intro h0
    have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := zModNeZero_8 (by norm_num) (by omega)
    apply h3
    push_cast
    linear_combination 4 * h1 - h0
  · exact detDistinct_12 hJImpl h2 1 one_ne_zero (by rwa [one_pow, one_mul])

end Corollaries.LargeModPImage
