module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.AddBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework
namespace SumBijNegInjTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem heightEqRange_2 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) {Q : ℕ} (hQ : 1 ≤ Q)
    (hg : ∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) :
    h.heightImpl (E.ringHomBound ((Q : L), 1)) =
      ∑ j ∈ Finset.range (2 * E.sumR), -h.onePoint ((E.ringHomBound ((Q : L), 1)).step ((E.sumR : ℝ) - j)) := by
  have hoff := IntegralBiUnionFinsetVolumeRealIocTheory.oneNeZeroSupportMonomial h E hg hQ
  have hI : BinaryForms.IsIntegerStepWithin (E.ringHomBound ((Q : L), 1)) E.sumR := by
    rw [← E.toData.stepIdentityUnusedVariablesEq hoff]
    exact E.toData.onePointInfty hoff.1
  show -∫ a, h.onePoint ((E.ringHomBound ((Q : L), 1)).step a) = _
  rw [hI.stepEqIoc (fun S => h.onePoint S) h.subEqZero_8 h.subEqZero_7, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_bij' (fun i _ => ((E.sumR : ℤ) - i).toNat) (fun j _ => (E.sumR : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have hz : ((((E.sumR : ℤ) - i).toNat : ℤ) : ℝ) = (((E.sumR : ℤ) - i : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have h2 : (E.sumR : ℝ) - (((E.sumR : ℤ) - i).toNat : ℝ) = (i : ℝ) := by
      push_cast at hz
      linarith
    rw [h2]

end SumBijNegInjTheory
end ZeroFreeHalfPlane.Field
