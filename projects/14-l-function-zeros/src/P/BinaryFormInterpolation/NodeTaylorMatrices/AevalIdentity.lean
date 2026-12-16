module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeSub

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.TaylorMatrix.NodeMulInvOfInvertibleTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction ArtinLSeries.NodeInterpolation ArtinLSeries.NodeInterpolation.TaylorMatrix

variable {k : ℕ} (node : Fin k → ℤ)

def finProdFinEquivInProof_5 (R : ℕ) : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := finProdFinEquiv

def matrixInProof_162 (R : ℕ) : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℤ :=
  Matrix.of fun n mulIdentity_23 => (Polynomial.X ^ (mulIdentity_23.2 : ℕ) * polynomialNode_2 node ^ (mulIdentity_23.1 : ℕ)).coeff n

def aevalIdentity_6 (c : ℤ) (e : ℕ) : Matrix (Fin e) (Fin e) ℤ :=
  Matrix.of fun m n => c ^ ((n : ℕ) - m) * ((n : ℕ).choose m : ℤ)


end ArtinLSeries.NodeInterpolation.TaylorMatrix.NodeMulInvOfInvertibleTheory
