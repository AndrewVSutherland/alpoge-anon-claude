import P.MilnorWoodMethod.FiberDiscriminants.RankEqDet
import P.MilnorWoodMethod.FiberDiscriminants.SubalgebraIdentity

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : ComputableIrreducibleCondition k d}

theorem monicEqNatDegree_8 (hG : IsAdmissibleSubalgebraCondition) (hF : SubalgebraCoeffConditionCondition) {B : Subalgebra ℂ ℂ⸨X⸩} {γ' : ℕ} (i : A ≤ B)
    (hA : OrderEncardCondition A γ) (hB : OrderEncardCondition B γ') (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1) {D D' : ℂ[X]}
    (hm : D.Monic) (hm' : D'.Monic) (hD : IsAlgClosedCondition k φ D) (hD' : IsAlgClosedCondition k (Subalgebra.inclusion i φ) D') :
    ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧ ∀ y ∈ B, aeval φ.1 η * y ∈ A := by
  obtain ⟨b, c, hb, hc, algebraMapInProof_157⟩ := hD
  obtain ⟨b', c', hb', hc', hStalkIdealBound_2⟩ := hD'
  obtain ⟨M, hM⟩ := hb'.isUnitEqFinsupp fun a => Subalgebra.inclusion i (b a)
  have hfin := (hF B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf).2.2.1
  have aevalEqEvalEval : C c * D = C c' * D' * M.det ^ 2 := pEqQ_5 <| by
    filter_upwards [algebraMapInProof_157, hStalkIdealBound_2, subalgebraIdentity_24 hF i hA hB hk hφ hf b] with T h₁ h₂ h₃
    rw [eval_mul, eval_C, ← h₁, ← h₃, detIdentity_15 (hfin T) hM, h₂, eval_mul, eval_mul, eval_C, eval_pow,
      mul_comm]
  have hdetImpl : M.det ≠ 0 := fun h => mul_ne_zero (C_ne_zero.2 hc) hm.ne_zero (by simp [aevalEqEvalEval, h])
  have hl := leadingCoeff_ne_zero.2 hdetImpl
  have hcoefImpl : c = c' * M.det.leadingCoeff ^ 2 := by
    simpa [hm.leadingCoeff, hm'.leadingCoeff] using congrArg leadingCoeff aevalEqEvalEval
  have hsum : ∀ q : Fin k → ℂ[X], ∑ a, aeval (Subalgebra.inclusion i φ) (q a) * Subalgebra.inclusion i (b a) =
      Subalgebra.inclusion i (∑ a, aeval φ (q a) * b a) := fun q => by
    simp only [map_sum, map_mul, aeval_algHom_apply]
  have hrank := hb'.rankEqDet hM hdetImpl (Subalgebra.toSubmodule (A.comap B.val)) fun y =>
    ⟨fun hy => let ⟨q, hq⟩ := (hb ⟨y.1, hy⟩).exists; ⟨q, by rw [hsum, ← hq]; rfl⟩,
      fun ⟨q, hq⟩ => by rw [hq, hsum]; exact (∑ a, aeval φ (q a) * b a).2⟩
  refine ⟨M.det * C M.det.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hdetImpl, ?_, ?_, fun y hy => ?_⟩
  · refine mul_left_cancel₀ (C_ne_zero.2 hc) ?_
    have h₁ : C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ = (1 : ℂ[X]) := by
      rw [← C_mul, mul_inv_cancel₀ hl, C_1]
    rw [aevalEqEvalEval, hcoefImpl, C_mul, C_pow]
    linear_combination (-(C c' * D' * M.det ^ 2) * (C M.det.leadingCoeff * C M.det.leadingCoeff⁻¹ + 1)) * h₁
  · rw [natDegree_mul_leadingCoeff_inv _ hdetImpl]
    exact (((hG.2 B γ' hB).2.2.1 A i _ hrank).1).isomorphicImpl hA
  · obtain ⟨q, hq⟩ := (hb' ⟨y, hy⟩).exists
    have h₁ := congrArg Subtype.val ((aevalIdentity_68 hM hq).trans (hsum _))
    rw [Subalgebra.coe_mul, polynomialIdentity_6] at h₁
    rw [map_mul, aeval_C, mul_right_comm]
    exact A.mul_mem (h₁ ▸ (∑ a, aeval φ (M.updateRow a q).det * b a).2) (A.algebraMap_mem _)

end Arithmetic.MilnorWood.PointedCurveAlgebra
