module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {ι κ : Type} [Fintype ι] [Fintype κ]

def tor (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.rationalMapDegreeDefect S t - d.deg S + d.deg (S ⊓ SubmoduleSystem.Sub.comap t ⊥) + d.deg (S.map t : A.M.Sub κ)

variable [DecidableEq κ]

def subInProof_134 {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : ℕ) : A.M.Sub (Fin m × κ) :=
  G ⊓ SubmoduleSystem.Sub.comap (Matrix.of fun p q : Fin m × κ => if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) ⊥

def matrixInProof_488 {m : ℕ} (j : Fin m) : Matrix κ (Fin m × κ) ℚ :=
  Matrix.of fun k q => if q = (j, k) then 1 else 0

def matrixInProof_477 {m : ℕ} (G : A.M.Sub (Fin m × κ)) : ℝ :=
  ∑ j : Fin m, d.rationalMapDegreeDefect (subInProof_134 G j) (matrixInProof_488 (κ := κ) j)

end ArtinLSeries.NodeInterpolation
