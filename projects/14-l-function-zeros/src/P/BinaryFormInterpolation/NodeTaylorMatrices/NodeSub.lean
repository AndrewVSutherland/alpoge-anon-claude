module

public import P.GaloisGeometryBaseChange.BaseChangeData.SubDeg
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace TaylorMatrix

variable {k : ℕ} (node : Fin k → ℤ)

def polynomialNode_2 : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (node w))

def univErase_2 (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (node w))

def matrixInProof_55 (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun mv mulIdentity_23 =>
    (Polynomial.taylor (node mv.2) (Polynomial.X ^ (mulIdentity_23.2 : ℕ) * polynomialNode_2 node ^ (mulIdentity_23.1 : ℕ))).coeff mv.1

def signType (f : ℤ[X]) (j : ℕ) : ℤ[X] := (f /ₘ polynomialNode_2 node ^ j) %ₘ polynomialNode_2 node

def PbImpl (b : ℕ) : Matrix (Fin (2 * b) × Fin k) (Fin (2 * b) × Fin k) ℤ :=
  Matrix.of fun mulIdentity_23 mv =>
    (signType node ((Polynomial.X - Polynomial.C (node mv.2)) ^ (mv.1 : ℕ) * univErase_2 node mv.2 ^ (2 * b))
      mulIdentity_23.1).coeff mulIdentity_23.2

variable {A : ArithmeticGaussianGeometry}

def subInProof_96 {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) : A.M.Sub (Fin (2 * b) × Fin k) :=
  SubmoduleSystem.Sub.pi fun v => BinaryForms.piSubspace (U v)

def subInProof_64 (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * b) × Fin k) :=
  SubmoduleSystem.Sub.pi fun v => BinaryForms.piSubspace fun m : Fin (2 * b) => (z v).step ((b : ℝ) - m)

def pull (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : A.M.Sub (Fin (2 * b) × Fin k) :=
  SubmoduleSystem.Sub.comap (intMatrixCast ℚ (matrixInProof_55 node b)) V

def matrixPowerSeries (d : ArakelovDegree A) (b : ℕ) (V : A.M.Sub (Fin (2 * b) × Fin k)) : ℝ :=
  d.deg V - d.deg (pull node b V)

end TaylorMatrix

end ArtinLSeries.NodeInterpolation
