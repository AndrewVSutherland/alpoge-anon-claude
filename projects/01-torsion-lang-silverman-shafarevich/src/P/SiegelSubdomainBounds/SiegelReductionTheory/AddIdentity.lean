import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.AnalyticAtValuationSubring
import P.SiegelSubdomainBounds.SiegelReductionTheory.SIdentityIsUnitIffNeZero
import P.SiegelSubdomainBounds.SiegelReductionTheory.Split
import P.SiegelSubdomainBounds.SiegelReductionTheory.IsSymmEqY
import P.SiegelSubdomainBounds.SiegelReductionTheory.AddIdentity2
import P.SiegelSubdomainBounds.SiegelReductionTheory.MatrixPosDef
import P.SiegelSubdomainBounds.SiegelReductionTheory.Submodule2
set_option autoImplicit false

namespace SiegelModularVarieties

theorem addIdentity_50 : IsSymmMatrixCondition := by
  intro g τ₀ h
  refine ⟨fun s hs => ⟨TransposeNonsingInvMulRightApplyTheory.isSymmGrpOver h hs, TransposeNonsingInvMulRightApplyTheory.linearMapMemKerMem h s⟩,
    fun Y hY hS => TransposeNonsingInvMulRightApplyTheory.isSymmEqY h hY hS, fun s hs => ⟨RhsFromRowsMulTheory.addIdentity_391 h hs,
      TransposeFromColsConjTransposeTheory.matrixPosDef_12 h hs⟩, fun 𝔩 parameterInProof_2 => FinrankRealOfComplexMulRightApplyTheory.sliceEqMinpolyIdentity 𝔩 parameterInProof_2 ?_⟩
  intro Y hY hS
  exact (TransposeNonsingInvMulRightApplyTheory.isSymmEqY h hY hS).exists

end SiegelModularVarieties
