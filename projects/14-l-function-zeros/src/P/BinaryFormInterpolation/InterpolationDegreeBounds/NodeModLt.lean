module

public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.GaloisGeometryBaseChange.BaseChangeData.MatrixEqZero

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace NodeInjInjectiveNodeData

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def mvPolynomialNeZero_3 (c : Fin k) (n : ℕ) : Fin k :=
  ⟨(n + c) % k, Nat.mod_lt _ (by have := F.two_le; omega)⟩

def evalDistinctElim (a : ℕ) (c : Fin k) : Matrix (Fin (k * (2 * F.intermediateFieldFrame))) (Fin (2 * F.intermediateFieldFrame) × Fin k) ℚ :=
  Matrix.of fun n fIff => (-1 : ℚ) ^ ((n : ℕ) / k) * ((2 * F.intermediateFieldFrame - fIff.1 + ((n : ℕ) / k) - 1).choose (((n : ℕ) / k)) : ℚ) *
    (F.u a (F.mvPolynomialNeZero_3 c n) fIff.2 : ℚ) ^ (-((2 * F.intermediateFieldFrame - fIff.1 + ((n : ℕ) / k) : ℕ) : ℤ))

def matrixInProof_456 (a : ℕ) (c : Fin k) (n : ℕ) : Matrix (Fin (k * (2 * F.intermediateFieldFrame))) (Fin (2 * F.intermediateFieldFrame) × Fin k) ℚ :=
  Matrix.of fun m fIff => if (m : ℕ) < n then F.evalDistinctElim a c m fIff else 0

def matrixInProof_372 (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.intermediateFieldFrame))) : Matrix Unit (Fin (2 * F.intermediateFieldFrame) × Fin k) ℚ :=
  Matrix.of fun _ fIff => F.evalDistinctElim a c n fIff

def submoduleInProof_106 (a : ℕ) (c : Fin k) (n : ℕ) : A.M.Sub (Fin (2 * F.intermediateFieldFrame) × Fin k) :=
  F.S ⊓ SubmoduleSystem.Sub.comap (F.matrixInProof_456 a c n) ⊥

def ProjectiveVarietiesCondition_3 (a : ℕ) (c : Fin k) (m : ℕ) : ℚ[X] :=
  Polynomial.C (a : ℚ) * Polynomial.X - Polynomial.C ((a : ℚ) * F.node (F.mvPolynomialNeZero_3 c m) + 1)

def matrixInProof_16 (a : ℕ) : Matrix (Fin (2 * F.intermediateFieldFrame) × Fin k) (Fin (2 * F.intermediateFieldFrame) × Fin k) ℚ :=
  diagonal fun fIff => (a : ℚ) ^ (-((2 * F.intermediateFieldFrame - fIff.1 : ℕ) : ℤ))

def nodeInProof_4 (a : ℕ) (w : Fin k) : ℚ × ℚ := (((F.mvPolynomialEqAeval a w).1 : ℚ), ((F.mvPolynomialEqAeval a w).2 : ℚ))

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation
