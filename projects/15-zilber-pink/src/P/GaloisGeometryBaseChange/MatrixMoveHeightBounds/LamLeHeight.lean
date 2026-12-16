module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.BinaryFormInterpolation.BinaryFormHeights.SupportMonomialData
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DWord
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.TruncTerm

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace SumSigmaSumUnivEqSumRangeTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem lamLeHeight {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) :
    h.W.IsStepGenerated (RedDisjointEmptyLeftTheory.lam E.z E.R) ∧ -h.onePoint (RedDisjointEmptyLeftTheory.lam E.z E.R) ≤ ∑ v, h.heightImpl (E.z v) := by
  have hw : ∀ i : RedDisjointEmptyLeftTheory.TruncCarrier E.R, h.W.IsStepGenerated ((E.z i.1).step (E.R i.1 - i.2)) :=
    fun i => (E.fin i.1).2 _
  refine ⟨BinaryForms.KroneckerWordTheory.submoduleSystem hw, le_of_eq ?_⟩
  unfold RedDisjointEmptyLeftTheory.lam
  rw [h.supportMonomialEqSum _ hw, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [IsGaloisSubTheory.heightEqIoc (E.fin v) (E.int v), RedDisjointEmptyLeftTheory.iocEqRange (E.R v)
    (fun a => h.onePoint ((E.z v).step a)), Fin.sum_univ_eq_sum_range
    (fun j => h.onePoint ((E.z v).step ((E.R v : ℝ) - (j : ℝ)))) (2 * E.R v)]

end SumSigmaSumUnivEqSumRangeTheory

end ZeroFreeHalfPlane.Field
