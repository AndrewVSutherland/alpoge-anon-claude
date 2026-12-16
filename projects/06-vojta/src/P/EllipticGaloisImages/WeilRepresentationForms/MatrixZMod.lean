module
public import P.EllipticGaloisImages.WeilRepresentationForms.DerivEval

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def rootSharpMordellConjecture_3 (t : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![t, 0; 0, 1]

def corollariesInProof_32 (i : ℕ) : ℕ := i / 3 + 1

def DepthCondition (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  X.det = (corollariesInProof_32 i : ZMod p) ∧
    (i % 3 = 0 ∧ X ≠ 0 ∧ zMod_12 X ψ = 0 ∨ i % 3 = 1 ∧ X ≠ 0 ∧ (∃ k : ZMod p, X = k • ψ) ∨
      i % 3 = 2 ∧ X = 0)

open Classical in
noncomputable def matrixZMod_11 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (DepthCondition ψ i), Finsupp.single (corollariesInProof_32 i, X) 1

noncomputable def expInProof_34 (hOMembership_4 hMinpolyIdentity_7 : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i % 3 = 1 then 0 else hOMembership_4 (corollariesInProof_32 i)) + (if i % 3 = 0 then 0 else hMinpolyIdentity_7 (corollariesInProof_32 i))

open Classical in
noncomputable def matrixZMod_10 (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.det = 0 ∧ zMod_12 X ψ = 0),
      Finsupp.single (0, X) 1 + q • Finsupp.single (0, 0) 1

noncomputable def matrixZMod_16 (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w' : ℕ → ℚ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  matrixZMod_10 q ψ + ∑ i ∈ Finset.range n, w' i • matrixZMod_11 ψ i

end Corollaries
