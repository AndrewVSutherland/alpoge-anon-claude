import P.GaussianGeometryEstimates.ShearFamilies.ArithmeticCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.filterInProof.MassSqrtSqTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.PminBigOperatorsTheory

theorem powEqRange_2 {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16} {α γ : σ}
    {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') (t : ℤ × ℤ)
    (ht : F.E.subalgebraMvPolynomial (atTopElim t)) :
    radius (F.ringHomBound t).shiftByNegFirstMoment ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.sumR), FiniteMassSubmoduleSystem.rank (F.E.sections (e + 1)) -
        (2 * F.E.sumR + 1) * ∑ v, (F.E.z v).firstMoment - F.E.sumR * (F.E.sumR + 1) * A.M.mass -
        (∑ v, (F.E.z v).firstMoment) ^ 2 := by
  have a := BinaryForms.Data.rangeEqSum F.E.toData ht.1
  have b := BinaryForms.Data.sumIdentity_3 F.E.toData ht.1
  rw [BinaryForms.Data.stepIdentityUnusedVariablesEq F.E.toData ht] at a b
  have hm : totalRank (A.M.Sub Unit) = 1 := A.mass
  rw [L2Filtration.powIdentity_3 hm, BaseRedAlgebraMapOnFunData.ringHomBound]
  rw [b]
  linarith

theorem hsDistNonneg (onePointInfty_2 : SubmoduleCondition_14) : SubmoduleCondition_18 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ radius (F.ringHomBound s).shiftByNegFirstMoment := dist_nonneg
  have n2Impl : 0 ≤ radius (F.ringHomBound s').shiftByNegFirstMoment := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq n2Impl, powEqRange_2 F s (onePointInfty_2 F s hs),
      powEqRange_2 F s' (onePointInfty_2 F s' hs')]

theorem arithmeticFilter_5 : SubmoduleConditionCondition_13 := fun _ _ _ onePointInfty_2 => hsDistNonneg onePointInfty_2

end Arithmetic.E.PminBigOperatorsTheory.filterInProof.MassSqrtSqTheory
