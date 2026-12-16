import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.Frame

noncomputable section

namespace Arithmetic.Hyperbolic.StarEvalTheory

open ConjTransposeContDiffTheory

variable {N R : ℕ}

def spaceInProof_3 (y : Space N) (l : Fin N) : Space N :=
  fun k => (if l = k then 1 else 0) - y l * star (y k) / (detIdentity y : ℂ)

def expBound (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (y : Space N) : ℝ :=
  (∑ l, distBound_4 (matrixInProof_115 c y) fun i => spaceInProof_3 y l ⬝ᵥ fun k => MvPolynomial.eval y (σ i k)) / detIdentity y

end Arithmetic.Hyperbolic.StarEvalTheory
