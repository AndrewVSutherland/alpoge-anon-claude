module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.AbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry Topology

private lemma jacobsonSpaceInProof (k : Type) [Field k] (V : SchemeToBaseSpecToBaseData k) :
    JacobsonSpace V.X :=
  LocallyOfFiniteType.jacobsonSpace V.toBase

theorem jacobsonSpaceIsLocallyClosed : OpensIsClosedCondition := by
  intro k _ V x U hx
  have := jacobsonSpaceInProof k V
  have hlc : IsLocallyClosed (closure ({x} : Set V.X) ∩ (U : Set V.X)) := by
    rw [Set.inter_comm]
    exact ⟨U, closure {x}, U.isOpen, isClosed_closure, rfl⟩
  obtain ⟨x', ⟨hclImpl, hU⟩, hx'⟩ := nonempty_inter_closedPoints
    (Z := closure ({x} : Set V.X) ∩ (U : Set V.X))
    ⟨x, subset_closure (Set.mem_singleton x), hx⟩ hlc
  exact ⟨x', hU, specializes_iff_mem_closure.mpr hclImpl, hx'⟩

end Arithmetic.V.SchemeSetting
