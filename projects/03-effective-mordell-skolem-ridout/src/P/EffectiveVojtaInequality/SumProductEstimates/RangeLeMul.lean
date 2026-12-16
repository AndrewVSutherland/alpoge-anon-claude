module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.IfFalseSumFilterTheory
open Finset
open scoped Classical

theorem rangeLeMul_3 {Ω : Type} (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (R K : ℕ) (E : ℕ → Ω → Prop) (F : Ω → Prop)
    (hEF : ∀ j ω, E j ω → F ω) (hK : ∀ ω, #((range R).filter fun j => E j ω) ≤ K) :
    ∑ j ∈ range R, μ.arithmeticOrder (E j) ≤ K * μ.arithmeticOrder F := by
  unfold matrixInProof_18.arithmeticOrder
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  have hw := hμ.1 ω
  by_cases hF : F ω
  · simp only [hF, if_true]
    have : ∑ j ∈ range R, (if E j ω then μ.w ω else 0) = #((range R).filter fun j => E j ω) * μ.w ω := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK ω) hw
  · simp only [hF, if_false, mul_zero]
    exact (Finset.sum_eq_zero fun j _ => by simp [show ¬ E j ω from fun h => hF (hEF j ω h)]).le

end Corollaries.SumProduct.IfFalseSumFilterTheory
