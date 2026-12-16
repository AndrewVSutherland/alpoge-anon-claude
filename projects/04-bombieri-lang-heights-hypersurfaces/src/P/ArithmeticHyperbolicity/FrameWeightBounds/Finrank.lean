import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.FrameWeightBounds.Frame

noncomputable section

namespace Arithmetic.Hyperbolic.Log.ConjTransposeValueTheory

open Arithmetic.Hyperbolic.ConjTransposeContDiffTheory

variable {N n R P : ℕ}

def imLmEqReLm (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → Space P) (X : ℂ → Space N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (value i l)

def valueConjTranspose (value : Fin R → Fin P → MvPolynomial (Fin N) ℂ)
    (h : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (L : ℂ → Fin (n + 1) → Space P) (X : ℂ → Space N)
    (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((imLmEqReLm value L X z).conjTranspose * matrixInProof_115 h (X z) * imLmEqReLm value L X z) a b

def finrankInProof_2 (U : ℂ → Fin n → Fin n → ℂ) (c : ℂ → Fin n → Space R) (z : ℂ) (j : Fin n) : Space R :=
  ∑ a, U z j a • c z a

end Arithmetic.Hyperbolic.Log.ConjTransposeValueTheory
