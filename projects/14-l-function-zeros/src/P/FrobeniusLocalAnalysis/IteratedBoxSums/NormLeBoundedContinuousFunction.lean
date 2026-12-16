module

public import P.GaloisReductionEstimates.LocalResidueTowers.TopLeToNNReal

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

def normLeBoundedContinuousFunction (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) : E.w.W.M.F :=
  E.spanUniv (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j)
    (fun j => if (j : ℕ) < k then F.X.X' j else F.X.X j)

theorem rEqIsLtEq (F : E.LocalLogConditionRLeTopLeData) : F.u = E.A • normLeBoundedContinuousFunction F F.r := by
  have h : ∀ j : Fin F.S.r, (j : ℕ) < F.r := fun j => F.r_eq ▸ j.isLt
  simp only [LocalLogConditionRLeTopLeData.u, normLeBoundedContinuousFunction, h, ite_true]

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory

end
