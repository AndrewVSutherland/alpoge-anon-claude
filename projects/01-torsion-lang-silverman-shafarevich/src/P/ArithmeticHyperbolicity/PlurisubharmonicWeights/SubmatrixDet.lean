import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open Matrix

namespace Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.VecMulVecStarTheory

variable {N R : ℕ}

def matrixInProof_205 (s : Fin R → Space N) (c : Matrix (Fin R) (Fin R) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i, ∑ k, c i k • vecMulVec (s k) (star (s i))

def matrixInProof_218 (y : Space N) : Matrix (Fin N) (Fin N) ℂ := 1 - vecMulVec y (star y)

def submatrixDet_2 (n : ℕ) (L : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (∑ α : Fin n → Fin N, (L.submatrix α α).det.re) / n.factorial

end Arithmetic.Hyperbolic.StepProofs.CardConditionCondition.VecMulVecStarTheory
