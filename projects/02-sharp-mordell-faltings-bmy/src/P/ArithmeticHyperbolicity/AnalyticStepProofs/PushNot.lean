import P.ArithmeticHyperbolicity.ModelsAndBlowups.PairIdentitySubalgebraMetric
import P.ArithmeticHyperbolicity.ModelsAndBlowups.IsReducedTensorProduct

open Arithmetic.Hyperbolic.IsReducedFiniteTypeTheory

namespace Arithmetic.Hyperbolic

theorem pushNotInProof_6 : ArithmeticHyperbolicCondition_23 := by
  intro hD k K κ ι _ _ _ _ _ _ _ n ξ t Δ Z c F G B hZImpl hc hB a1 O hO
  classical
  by_contra hNeInProof
  push Not at hNeInProof
  obtain ⟨a0, -, ha0⟩ :=
    Finset.exists_max_image Finset.univ (fun a => O.valuation (subalgebraMetric ξ t (F a)))
    ⟨a1, Finset.mem_univ _⟩
  obtain ⟨j0Impl⟩ := ‹Nonempty κ›
  have hlt : ∀ j, O.valuation (subalgebraMetric ξ t (G j)) < O.valuation (subalgebraMetric ξ t (F a0)) :=
    fun j => (hNeInProof j).trans_le (ha0 a1 (Finset.mem_univ _))
  have hv0Impl : O.valuation (subalgebraMetric ξ t (F a0)) ≠ 0 := ne_bot_of_gt (hlt j0Impl)
  have rEqZero : subalgebraMetric ξ t (F a0) ≠ 0 := fun h0 => hv0Impl (by rw [h0, map_zero])
  refine pairIdentitySubalgebraMetric hD (fun B _ _ _ _ => isReducedTensorProduct k B) hZImpl hc hB O hO a0 rEqZero
    (fun a => ?_) (fun j => ?_)
  · rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (ha0 a (Finset.mem_univ _)) zero_le
  · rw [map_div₀]
    exact (div_lt_one₀ (pos_iff_ne_zero.2 hv0Impl)).2 (hlt j)

end Arithmetic.Hyperbolic
