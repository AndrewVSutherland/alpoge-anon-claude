module
public import P.DiophantineApplications.CurveFunctionFields.CharZeroTranscendentalCondition
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields

namespace ValuationSubringIsIntegralCondition

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem rangeIff_24 (t : K) (O : ValuationSubring K) :
    Set.range (algebraMap k K) ∪ {t} ⊆ (O.toSubring : Set K) ↔ AlgebraMapCondition_8 k K O ∧ t ∈ O := by
  simp only [Set.union_subset_iff, Set.singleton_subset_iff, Set.range_subset_iff]
  rfl

theorem valuationSubringIffIntegralClosure (t x : K) :
    x ∈ valuationSubringInProof_23 k K t ↔ x ∈ integralClosure (Subring.closure (Set.range (algebraMap k K) ∪ {t})) K := by
  rw [← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset, Subring.mem_iInf]
  refine ⟨fun h V ↦ ?_, fun h O hO ht ↦ ?_⟩
  · obtain ⟨hc, ht⟩ := (rangeIff_24 t V.1).1 V.2
    exact h V.1 hc ht
  · exact h ⟨O, (rangeIff_24 t O).2 ⟨hO, ht⟩⟩

end ValuationSubringIsIntegralCondition

open ValuationSubringIsIntegralCondition in
theorem adjoinEqRingClosureMemIntegral : ValuationSubringIsIntegralCondition := by
  intro k K _ _ _ t x
  rw [valuationSubringIffIntegralClosure, ← Algebra.adjoin_eq_ring_closure, mem_integralClosure_iff]
  exact Iff.rfl

end Arithmetic.CurveFunctionFields
