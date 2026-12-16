import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.PointedCurveHeights.PointedCurveNormalForms.AdjoinIdentity
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage
import P.PointedCurveHeights.PointedCurveNormalForms.InjectiveEqAlgebraMap

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

theorem coeffConditionHC : ArithmeticGenusCondition_10 := by
  intro extInProof_5 R _ g C hC
  refine ⟨FinsumInductionImageSubsetRangeTheory.valuationSubringAtPrimeIff hC, fun j hj => FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC hj,
    fun C' hC' hg hr => FinsumInductionImageSubsetRangeTheory.cIdentity_8 hC hC' hg hr, FinsumInductionImageSubsetRangeTheory.adjoinIdentity_4 hC,
    fun μ => ?_, fun R' _ ρ => ⟨BaseChange.isAdmissibleInProof_2 ρ hC, BaseChange.evalIdentity_70 ρ C, BaseChange.singleIdentityMapOne ρ,
      fun y hy => BaseChange.adjoinInductionMemMem ρ hy, fun C' μ Φ Φ' _ h latticeInProof_18 hcomm => BaseChange.existsSubsemiringDepUnits ρ h latticeInProof_18 hcomm⟩,
    fun R₀ _ ρ hρ hc => BaseChange.existsIsAdmissible ρ hρ hC (FinsumInductionImageSubsetRangeTheory.valuationSubringAtPrimeIff hC) hc⟩
  obtain ⟨Φ, hΦ, hcoImpl⟩ := ((extInProof_5 R).2 μ).1
  obtain ⟨C', h1, h2, h3, h4, h5, h6Impl⟩ := ModelRedGradeData.wittVectorIdentity_14 hC hΦ hcoImpl
  exact ⟨C', Φ, h1, h2, h3, hcoImpl, h4, h5, h6Impl⟩

end Arithmetic.MilnorWood.GenusImpl.NormalForms
