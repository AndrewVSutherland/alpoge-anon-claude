module
public import P.BinaryFormInterpolation.RationalMapPullbacks.GenFam
public import P.BinaryFormInterpolation.RationalMapPullbacks.VAddLeGenFam
public import P.BinaryFormInterpolation.RationalMapPullbacks.MatrixOnePoint2

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinLSeries.SubalgebraAbsoluteValueCondition
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {F G : K[X]} {𝔟 : SaturatedFamily M}

theorem vAddLeGenFam (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (hConstBound : 𝔟.HasFiniteDegree) (s : OnePoint K) (z : M.F) :
    (vAdd s (maxNatDegree F G) (elimVAdd (onePoint_4 F G s) F G) : ℝ) * 𝔟.isIntegralToSubring (toZeroMatrix (onePoint_4 F G s)) z ≤
      (genFam F G (maxNatDegree F G) 𝔟).isIntegralToSubring (toZeroMatrix s)
        ((vAdd s (maxNatDegree F G) (elimVAdd (onePoint_4 F G s) F G) : ℝ≥0) • z) := by
  exact FibreIsCoprimeTheory.vAddLeGenFam_2
    (fun _ _ _ hFG hδ hConstBound hψ z => IntegralCompAddDivRootMultiplicityTheory.vAddLeMatrix hFG hδ hConstBound hψ z) hFG hδ hConstBound s z

end ArtinLSeries.SubalgebraAbsoluteValueCondition
