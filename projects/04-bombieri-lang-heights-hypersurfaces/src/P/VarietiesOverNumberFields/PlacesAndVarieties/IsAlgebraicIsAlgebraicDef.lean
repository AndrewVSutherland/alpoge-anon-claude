module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.NotDimElim
public import P.VarietiesOverNumberFields.PlacesAndVarieties.AlgebraicIndependentGt
public import P.VarietiesOverNumberFields.PlacesAndVarieties.ExistsHsMulNeZero

@[expose] public section

namespace Arithmetic.CompleteVarieties
open Variety

theorem isAlgebraicIsAlgebraicDef : ArithmeticCondition_34 := by
  intro hP hE hD hC k _ _ V A hA
  by_cases h : Algebra.IsAlgebraic (ArithmeticCondition_34.intermediateFieldInProof_29 A) V.K
  · obtain ⟨m, s, s', hs, hind⟩ := ArithmeticCondition_34.algebraicIndependentGt_5 hE hD A h
    obtain ⟨m₀, hm₀, f₀, hf₀, hs₀⟩ := ArithmeticCondition_34.existsAndEventuallyFilter A hA
    exact ArithmeticCondition_34.existsHsMulNeZero A m s s' (fun i => (hs i).2) hind hm₀ hf₀ hs₀
  · rw [Algebra.isAlgebraic_def] at h
    simp only [not_forall] at h
    obtain ⟨y, hy⟩ := h
    exact absurd hA (ArithmeticCondition_34.notDimElim hP hE hD hC A hy)

end Arithmetic.CompleteVarieties
