module

public import P.BinaryFormInterpolation.NodePolynomials.Delta

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodePrimesTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

def matrixInProof_304 (c : ℤ) (b e : ℕ) : Matrix (Fin b) (Fin e) ℤ :=
  Matrix.of fun j n => ((n : ℕ).choose (j : ℕ) : ℤ) * c ^ ((n : ℕ) - j)

def low (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if p.2 < m then 1 else 0

def matrixInProof_358 (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix ι (ι × Fin k) ℤ :=
  selImpl ℤ fun j : ι => (j, m)

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

def univFilter_17 (b : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ b

def univErase_5 (b i : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ Finset.univ.erase m, (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ (if w < m then i - b else i)

def polynomialNode (i : ℕ) (v : Fin k) : ℤ[X] := ((F.univErase v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i

def subInProof_130 (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b : ℕ) (v : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  A.realize ℓ (𝔟.supportMemIdeal (F.E.g v) b)

def subInProof_15 (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  SubmoduleSystem.Sub.pi fun v => (subInProof_130 F ℓ 𝔟 b v).map (polyMulMatrix (polynomialNode F i v) b b)

def subInProof_133 (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b e : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  (A.realize ℓ (𝔟.b e)).map (F.matrixInProof_231 b e)

def subInProof_127 (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b e : ℕ) (m : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  (A.realize ℓ (𝔟.b e)).map (matrixInProof_304 (F.node m) b e)

end ArtinLSeries.NodeInterpolation.NodePrimesTheory
