module

public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.RationalPointApproximation.TruncationBounds.ValuationLamCondition

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

section General

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def iccImage (intermediateFieldFrame b : ℕ) : Finset ℕ := (Finset.Icc 1 (2 * intermediateFieldFrame / b)).image (· * b)

def subInProof_93 (g : Matrix (Fin 2) (Fin 2) K) (intermediateFieldFrame b : ℕ) (B : ℕ → SaturatedFamily M) : M.Sub (Fin (2 * intermediateFieldFrame)) :=
  ⨆ i ∈ iccImage intermediateFieldFrame b, ((B i).supportMemIdeal g i).map (polyMulMatrix ((Polynomial.X : K[X]) ^ (2 * intermediateFieldFrame - i)) i (2 * intermediateFieldFrame))

def subInProof_95 (g : Matrix (Fin 2) (Fin 2) K) (intermediateFieldFrame b : ℕ) (B : ℕ → SaturatedFamily M) (z : M.F) : ℝ :=
  FiniteMassSubmoduleSystem.rank (subInProof_93 g intermediateFieldFrame b B) - FiniteMassSubmoduleSystem.rank (subInProof_93 g intermediateFieldFrame b B ⊓ mulEqPrime z intermediateFieldFrame)

def iccImage_2 (intermediateFieldFrame b : ℕ) (B : ℕ → SaturatedFamily M) : ℝ :=
  ∑ i ∈ iccImage intermediateFieldFrame b, (B i).rank * (2 * (i : ℝ) * b - (b : ℝ) ^ 2)

end General

namespace NodeInjInjectiveNodeData

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def subInProof_46 (b : ℕ) (B : ℕ → SaturatedFamily A.M) (v : Fin k) : A.M.Sub (Fin (2 * F.intermediateFieldFrame)) := subInProof_93 (F.E.g v) F.intermediateFieldFrame b B

def subInProof_83 (b : ℕ) (B : ℕ → SaturatedFamily A.M) : A.M.Sub (Fin (2 * F.intermediateFieldFrame) × Fin k) := SubmoduleSystem.Sub.pi (F.subInProof_46 b B)

def delta (b : ℕ) (B : ℕ → SaturatedFamily A.M) (v : Fin k) : ℝ := subInProof_95 (F.E.g v) F.intermediateFieldFrame b B (F.E.z v)

def padicValIntInProof_3 (ℓ : Nat.Primes) (v : Fin k) : ℝ := 2 * (2 * F.intermediateFieldFrame : ℕ) * padicValInt ℓ (F.metricStrictBound v)

def matrixInProof_231 (b e : ℕ) : Matrix (Fin b × Fin k) (Fin e) ℤ :=
  Matrix.of fun fIff n => ((n : ℕ).choose (fIff.1 : ℕ) : ℤ) * F.node fIff.2 ^ ((n : ℕ) - fIff.1)

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation
