import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem twoOut : ArithmeticConditionCondition_46 := by
  intro sk L Ω F _ _ _ _ S S' M M' e T two casesZero out
  have nd : ∀ β, β ∈ S'.rangeBound ↔ e.up β ∈ S.rangeBound := fun β => by
    rw [S'.rangeBoundIffOnePoint, ← e.up.injective.ne_iff, casesZero, FintFieldAlgRedData.next]
    split_ifs with h
    · have : e.up β ∈ S.rangeBound := S.rangeBoundIffOnePoint.mpr fun h' => out β.1 (by rwa [h', e.fst] at h)
      exact iff_of_true ((sk L S).2.2.2.1 _ this (two _ h)).2.1 this
    · exact S.rangeBoundIffOnePoint.symm
  refine ⟨nd, fun i => ?_⟩
  rw [(sk L S).1, (sk L S').1, e.genusImpl]
  congr 2
  refine Finset.card_bij (fun β _ => e.up β) (fun β h => ?_) (fun _ _ _ _ h => e.up.injective h) fun γ h => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(nd β).mp h1, by rw [e.fst, h2]⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    obtain ⟨β, rfl⟩ := e.gEqInl γ i h2
    exact ⟨β, Finset.mem_filter.mpr ⟨(nd β).mpr h1, e.ι.injective (by rw [← e.fst, h2])⟩, rfl⟩

end Arithmetic.Parshin.Loc
