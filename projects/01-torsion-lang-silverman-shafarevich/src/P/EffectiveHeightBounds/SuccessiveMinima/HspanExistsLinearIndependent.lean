import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition

namespace Arithmetic.FixedDegree
open Module Matrix

namespace MatrixInjectiveCondition

variable {L ι : Type} [Field L] [Fintype ι] {n : ℕ}

theorem submoduleEqTop_11 (M : Matrix ι (Fin n) L) (h : Function.Injective M.mulVec) :
    Submodule.span L (Set.range M.row) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank]
  exact LinearMap.finrank_range_of_inj (f := M.mulVecLin) h

end MatrixInjectiveCondition

open MatrixInjectiveCondition in
theorem hspanExistsLinearIndependent_2 : MatrixInjectiveCondition := by
  intro L ι _ _ _ n M h
  obtain ⟨κ, a, ha, hspanImpl, hli⟩ := exists_linearIndependent' L M.row
  rw [submoduleEqTop_11 M h] at hspanImpl
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let b := Basis.mk hli hspanImpl.ge
  have hcard : Fintype.card κ = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent L (M.submatrix (a ∘ e.symm) id).row :=
    hli.comp e.symm e.symm.injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows) |>.ne_zero

end Arithmetic.FixedDegree
