module
public import P.EllipticGaloisImages.NonSplitCartan.NotZModCondition

@[expose] public section

namespace Corollaries.LargeModPImage

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem TraceZModCondition.addIdentity_381 (hJImpl : TraceZModCondition J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : α * J = J * α) :
    ∃ x y : ZMod p, α = x • 1 + y • J := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (TraceZModCondition.mulNeZero_5 hJImpl)
  have hd : J 1 1 = -J 0 0 := by
    have := hJImpl.1
    rw [trace_fin_two] at this
    linear_combination this
  have mulIdentity_22 := congrFun (congrFun h 0) 0
  have hPermIdentity := congrFun (congrFun h 0) 1
  simp only [mul_apply, Fin.sum_univ_two, hd] at mulIdentity_22 hPermIdentity
  refine ⟨α 0 0 - J 0 0 * α 0 1 / J 0 1, α 0 1 / J 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd] <;> field_simp
  · ring
  · linear_combination -mulIdentity_22
  · linear_combination -hPermIdentity

theorem TraceZModCondition.traceIdentity_39 (hJImpl : TraceZModCondition J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : α.trace = 0 ∧ (α * J).trace = 0 := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (TraceZModCondition.mulNeZero_5 hJImpl)
  have hd : J 1 1 = -J 0 0 := by
    have := hJImpl.1
    rw [trace_fin_two] at this
    linear_combination this
  have h' : α * J + J * α = 0 := by rw [h, neg_add_cancel]
  have mulIdentity_22 := congrFun (congrFun h' 0) 0
  have hPermIdentity := congrFun (congrFun h' 0) 1
  simp only [Matrix.add_apply, Matrix.zero_apply, mul_apply, Fin.sum_univ_two, hd] at mulIdentity_22 hPermIdentity
  have ht : α 0 0 + α 1 1 = 0 := by
    have : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination hPermIdentity
    exact (mul_eq_zero.mp this).resolve_left hb
  refine ⟨by rw [trace_fin_two]; exact ht, ?_⟩
  rw [trace_fin_two]
  simp only [mul_apply, Fin.sum_univ_two, hd]
  linear_combination mulIdentity_22 - J 0 0 * ht

end Corollaries.LargeModPImage
