import P.EffectiveAbelianVarieties.RiemannForms.Saturation
import P.EffectiveAbelianVarieties.RiemannForms.TraceAddMonoidHomSubtype
import P.EffectiveAbelianVarieties.RiemannForms.MatrixMatrix
import P.EffectiveAbelianVarieties.RiemannForms.ComputablePredComputable

namespace ExplicitAbelianVarieties

open Matrix StarRingStarSubalgebraTheory Module

theorem existsIsIntegralFunctionField : ComputableMatrixCondition_4 := by
  refine ⟨toRowsInProof, by unfold toRowsInProof; fun_prop, fun κ _ _ j E N hN h hF T hT => ?_⟩
  obtain ⟨_, hs⟩ := h.starEqMul_2
  let i : subringMatrix j →ₗ[ℤ] Matrix κ κ ℤ := (subringMatrix j).subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have : Module.Finite ℤ (subringMatrix j) := .of_injective i hi
  have : Module.IsTorsionFree ℤ (subringMatrix j) := hi.moduleIsTorsionFree i (map_smul i)
  obtain ⟨n, hn, hx⟩ := (hF.matrixMatrix_5 h hs).nNeAddSubgroup (h.traceAddMonoidHomSubtype hs) (by simpa using hN)
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (by
      rw [finrank_matrix, finrank_self, mul_one, sq]
      exact Nat.mul_le_mul hN hN)) ⟨T, hT⟩
  refine ⟨n, hn, ?_⟩
  have := AddSubgroup.mem_map_of_mem (subringMatrix j).subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, le_of_eq_of_le ?_ hy⟩
  change (y.1 * (E⁻¹ * y.1ᵀ * E)).trace = ((star y).1 * y.1).trace
  rw [mul_assoc, ← hs, nonsing_inv_mul_cancel_left _ _ h.hMulIdentity_2, trace_mul_comm]

end ExplicitAbelianVarieties
