import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace subtypeFinite

def SmoothCurveFieldCarrier (F ι : Type) [Field F] (K : ι → Type) [∀ i, CommRing (K i)] [∀ i, Algebra F (K i)] :
    Type := {i : ι // ∃ C : SmoothCurve F, Nonempty (C.field ≃ₐ[F] K i)}

end subtypeFinite

theorem subtypeFinite : BirationalCMFieldPropertiesCondition_9 := by
  intro hB F ι _ _ K _ _
  let A := subtypeFinite.SmoothCurveFieldCarrier F ι K
  have : Finite A := Subtype.finite
  let e : A ≃ Fin (Nat.card A) := Finite.equivFin A
  refine ⟨Nat.card A, fun j => Classical.choose (e.symm j).2, ?_, ?_⟩
  · exact Finite.card_subtype_le _
  · intro C' i ⟨f⟩
    let x : A := ⟨i, C', ⟨f⟩⟩
    refine ⟨e x, ?_⟩
    have hy : e.symm (e x) = x := e.symm_apply_apply x
    show C'.SmoothCurveCondition (Classical.choose (e.symm (e x)).2)
    generalize e.symm (e x) = y at hy ⊢
    subst hy
    obtain ⟨g⟩ := Classical.choose_spec x.2
    exact (hB F C' _).2 ⟨f.trans g.symm⟩

end Arithmetic.SmoothCurve
