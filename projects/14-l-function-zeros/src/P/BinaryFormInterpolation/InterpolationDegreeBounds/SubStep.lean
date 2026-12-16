module
public import P.BinaryFormInterpolation.InterpolationDegreeBounds.AbsAddLeGcongr

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def subInProof_102 (q intermediateFieldFrame k : ℕ) (A : M.Sub (Fin (2 * intermediateFieldFrame))) : M.Sub (Fin q) :=
  A.map (polyMulMatrix ((X : K[X]) ^ k) (2 * intermediateFieldFrame) q) ⊔ (subInProof_25 (0 : M.F) q).step ((k + 2 * intermediateFieldFrame : ℕ) : ℝ)

end ArtinLSeries.NodeInterpolation.mvPolynomialInProof_54.BoundCondition
