module
public import P.GaloisGeometryBaseChange.BaseChangeData.Ext
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem spanEqSum_5 {h : SubmoduleMaskElimMaskData L} {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) :
    (boxSum s p).firstMoment = ∑ i ∈ s, (p i).firstMoment := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).firstMoment = (l.map L2Filtration.firstMoment).sum := by
    intro l
    induction l with
    | nil => simpa using L2Filtration.valueEqZero_6
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, L2Filtration.addIdentity, ih]
  unfold boxSum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem yIdentity_5 {h : SubmoduleMaskElimMaskData L} {y : h.W.M.F} (hm : y.firstMoment = 0) : y.shiftByNegFirstMoment = y := by
  have h1 : dist y.shiftByNegFirstMoment y = |y.firstMoment| := by
    rw [dist_comm]
    exact Ultralimits.TransIsBigOCeilLtAddOneTheory.distIdentity_7 (by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact h.W.mass) y
  rw [hm, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem valueEqZero_96 {h : SubmoduleMaskElimMaskData L} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, MixedSampleSpace → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (ZeroFreeHalfPlane.normLeBoundedContinuousFunction h.W Z t).firstMoment = 0 := by
  unfold ZeroFreeHalfPlane.normLeBoundedContinuousFunction
  rw [spanEqSum_5]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [L2Filtration.mulIdentity_2, ZeroFreeHalfPlane.valueEqZero_44 h.W (hL j), mul_zero]

end ZeroFreeHalfPlane.Field.QuantitativeImpl
