module
public import P.EllipticGaloisImages.LargeImageFrames.Frame

@[expose] public section

namespace Corollaries.LargeModPImage

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

theorem finiteDimensionalLeIndex {F : Type} [Field F] [CharZero F]
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (S : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (hS : E.fixingSubgroup ≤ S) :
    ∃ F' : IntermediateField F (AlgebraicClosure F), FiniteDimensional F F' ∧
      finrank F F' ≤ S.index ∧ F'.fixingSubgroup ≤ S := by
  have hIsOpenEqUpperHalfPlane : IsOpen (S : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    Subgroup.isOpen_mono hS E.fixingSubgroup_isOpen
  have hIntermediateFieldIdentity_42 : (IntermediateField.fixedField S).fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, S.isClosed_of_isOpen hIsOpenEqUpperHalfPlane⟩
  have hfin : finrank F (IntermediateField.fixedField S) = S.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hIntermediateFieldIdentity_42]
  have hFixingSubgroupDistinct : E.fixingSubgroup.index ≠ 0 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  have hIndexDistinct : S.index ≠ 0 := fun h0 =>
    hFixingSubgroupDistinct (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hS))
  have : FiniteDimensional F (IntermediateField.fixedField S) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact Nat.pos_of_ne_zero hIndexDistinct)
  exact ⟨IntermediateField.fixedField S, this, hfin.le, hIntermediateFieldIdentity_42.le⟩

end Corollaries.LargeModPImage
