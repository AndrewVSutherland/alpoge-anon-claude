module
public import P.SmallPlaneModels.ChartEquations.EqZeroSolveMatrixMapRingHomData
public import P.SmallPlaneModels.ChartEquations.SubringEqB

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

theorem algebraMapGt_19 {Ω : Type} (F : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)] (H : Ω → ℝ)
    (k : Ω → Type) [∀ o, Field (k o)] [∀ o, Algebra (F o) (k o)] :
    EqZeroSolveMatrixMapRingHomData fun o => (algebraMap (F o) (k o)).comp (subringInProof_31.valueImpl (F := F) (H := H) o) := by
  refine ⟨fun b hb => ?_, fun m n _ _ M b h => ?_, fun m n _ _ M c γ _ l hγ hl => ?_⟩
  · apply Subtype.ext
    funext o
    have := hb o
    rw [RingHom.comp_apply, map_eq_zero] at this
    exact this.trans (map_zero (subringInProof_31.valueImpl (F := F) (H := H) o)).symm
  · exact subringInProof_31.subringEqB M b k h
  · exact subringInProof_31.mulVecEqAlgebraMap M k c γ hγ l hl

end Arithmetic.CurveReduction
