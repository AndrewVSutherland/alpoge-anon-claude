import P.TranscendenceValuations.TrdegIntermediateFields.SubfieldCountableCondition
import P.TranscendenceValuations.ResidueMaps.TransitionMap

set_option autoImplicit false
namespace UniformPoints.AdjoinXAddOneMulTheory.C
open IntermediateField UniformBounds UniformPoints.IsTranscendenceBasisAtTopTheory Set

theorem valuationSubringIsDiscrete (factorialBound : UniformBounds.NumberFieldFinrankCondition_2) (h : IsCMCondition) : GeneralTypeAdjoinCondition := by
  intro n k K _ _ _ _ z D fg aMemIntermediateField tb du gt m hm
  have e : ∀ m g, ValuationSubringSubalgebraCondition D (fun _ => 1) m g ↔ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
      ∃ u : Fin n → O, O.valuation g ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m := fun m g => forall₃_congr fun O _ _ => by
    simp only [ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
    exact ⟨fun p => (IsDiscreteValuationRing.exists_irreducible O).elim p, fun p _ _ => p⟩
  have e' : ∀ g, GT.Regular D m g ↔ ValuationSubringSubalgebraCondition D (fun _ => 1) m g := fun g => Iff.trans (forall₃_congr fun O _ _ => exists_comm.trans (exists_congr fun u => by
    rw [← map_pow, O.valuation_le_iff]
    exact exists_congr fun _ => eq_comm)) (e m g).symm
  simp only [e']
  obtain ⟨l, -, g, g0Impl, q⟩ := (factorialBound k K fg (Fin n) z D ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ _ z).1 gt
  have s : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → ValuationSubringSubalgebraCondition D (fun _ => 1) l (a * g) := fun a p => (e l _).2 fun O d c => by
    obtain ⟨u, u1, primrecGtUnpair⟩ := (q O ⟨d, c⟩).smul (γ' := 1) (mul_inv_le_one_of_le₀ (p O) zero_le)
    exact ⟨fun i => ⟨u i, u1 i⟩, primrecGtUnpair.trans_eq (one_mul _)⟩
  refine h n k K z D fg aMemIntermediateField tb du (fun _ => 1) ∅ (fun _ _ => rfl) ⟨l, ⟨fun a => (tb.isAlgebraic.1 a).tower_top_of_subalgebra_le (B := (insertDistinct_2 D (fun _ => 1) l).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin _ _ ⟨_, _, s _ (heightBound z · i), s 1 fun O => (map_one _).trans_le (oneBound_2 z O), ?_⟩))⟩⟩ m hm
  rw [one_mul, mul_div_cancel_right₀ _ g0Impl]

end UniformPoints.AdjoinXAddOneMulTheory.C
