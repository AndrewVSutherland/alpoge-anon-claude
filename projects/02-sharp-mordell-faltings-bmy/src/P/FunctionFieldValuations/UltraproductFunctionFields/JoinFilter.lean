import P.FunctionFieldValuations.UltraproductFunctionFields.BoundedDegree

namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open AlgebraicFunctionFields.V
open scoped Classical

theorem joinFilter (h : ValuationDataValuationData_7) : ValuationSubringTranscendental_2 := by
  intro K L _ _ _ _ _ _ W hW U s F hU hs ⟨x₀, hx₀, hUInProof⟩ hO hV
  obtain ⟨f, aevalMemSubmodule_2, hc, hl⟩ := h.join K L W hW (s.filter (Transcendental K)) ⟨x₀, Finset.mem_filter.2 ⟨hx₀, hUInProof⟩⟩
    fun x hx => (Finset.mem_filter.1 hx).2
  have comp : ∀ V ∈ isReducedCompleteOrthogonal W f, (∀ x ∈ s, x ∈ V.V) → F ∈ V.V := fun V m H => by
    rw [hc] at m
    obtain ⟨x, hx, m⟩ := Set.mem_iUnion₂.1 m
    exact hV V H x (Finset.mem_filter.1 hx).1 m
  by_cases mv : MatrixAlgCondition K U f
  · exact comp ⟨U, hU, f, mv⟩ mv hs
  obtain ⟨-, -, -, hb, hQ⟩ := h.basic K L W hW
  have lw := h.contractInProof K L W hW f aevalMemSubmodule_2
  have mem : ∀ U' : ValuationSubring L, HermiteCondition W U' → detLog W f U' = detLog W f U → ∀ x ∈ s, x ∈ U' := by
    intro U' hU' e x hx
    by_cases matrixAddBoundGt : Transcendental K x
    · refine (lw U' hU').2.2.1 (e ▸ ?_)
      obtain m | m := hl U hU x (Finset.mem_filter.2 ⟨hx, matrixAddBoundGt⟩)
      · exact m
      · have x0 : x ≠ 0 := fun z => matrixAddBoundGt (z ▸ isAlgebraic_zero)
        have v1 := (U.valuation_le_one_iff _).2 ((lw U hU).2.2.1 m)
        have v2 := (U.valuation_le_one_iff _).2 (hs x hx)
        have := (lw U hU).2.2.2.1 _ m (le_antisymm v1 (by
          rw [map_inv₀]; exact (one_le_inv₀ ((Valuation.pos_iff _).2 x0)).2 v2))
        rwa [inv_inv] at this
    · obtain ⟨a, rfl⟩ : ∃ a, algebraMap K L a = x := by
        by_contra c
        exact matrixAddBoundGt (transcendentalInProof_6 (not_exists.1 c))
      exact (hU' a).2 ((hU a).1 (hs _ hx))
  refine (lw U hU).2.2.1 (h.locality K L W hW f aevalMemSubmodule_2 U hU mv F (fun b m e => ?_) fun Q e => ?_)
  · exact comp b.1 m fun x hx => (((hb b).2 x).2.1.1 (mem _ (hb b).1 e x hx)).1
  · exact hO Q.1.valuationSubring (fun c => algebraMapLeOne Q c) fun x hx => (((hQ Q).2 x).2.1.1 (mem _ (hQ Q).1 e x hx)).1

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
