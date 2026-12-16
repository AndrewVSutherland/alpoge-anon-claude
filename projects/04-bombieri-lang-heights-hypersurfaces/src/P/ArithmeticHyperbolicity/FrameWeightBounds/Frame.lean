import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.ConjTransposeContDiffTheory

variable {N n R : ℕ}

def imLmEqReLm (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (L : ℂ → Fin (n + 1) → Space N) (X : ℂ → Space N)
    (z : ℂ) : Matrix (Fin R) (Fin n) ℂ :=
  Matrix.of fun i a => L z a.succ ⬝ᵥ fun l => MvPolynomial.eval (X z) (σ i l)

def matrixInProof_115 (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ) (y : Space N) : Matrix (Fin R) (Fin R) ℂ :=
  Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2) / (detIdentity y : ℂ)) (c i j)

def valueConjTranspose (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ)
    (L : ℂ → Fin (n + 1) → Space N) (X : ℂ → Space N) (z : ℂ) : Fin n → Fin n → ℂ :=
  fun a b => ((imLmEqReLm σ L X z).conjTranspose * matrixInProof_115 c (X z) * imLmEqReLm σ L X z) a b

def frameInProof_18 (U : ℂ → Fin n → Fin n → ℂ) (B : ℂ → Fin n → Space N) (z : ℂ) (j : Fin n) : Space N :=
  ∑ a, U z j a • B z a

end Arithmetic.Hyperbolic.ConjTransposeContDiffTheory
