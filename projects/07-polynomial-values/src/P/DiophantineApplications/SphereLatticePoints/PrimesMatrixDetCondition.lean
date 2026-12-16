module
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.FoundationsLemmas
public import Mathlib.NumberTheory.Padics.PadicNorm

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.FramesImpl
open MvPolynomial Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData

variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

open Classical in
def logMatrixDet (z : Z → ℚ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (I : σ → σ ⊕ ν) (b : Nat.Primes → σ → σ ⊕ ν) : ℝ :=
  Real.log |((matrixDet_3 x v I : ℚ) : ℝ)| +
    ∑ᶠ q : Nat.Primes, (Real.log ((padicNorm q (matrixDet_3 x v (b q)) : ℚ) : ℝ) -
      if (∀ j, z j ≠ 0 → padicNorm q (z j) = 1) ∧ ∃ s, padicNorm q (x (b q s)) ≠ 1 then Real.log (q : ℕ) else 0)

def PrimesMatrixDetCondition : Prop := ∀ (Z σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (z : Z → ℚ)
  (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (E : ℝ), ValuationAevalCondition z x v E ↔
    ∀ (I : σ → σ ⊕ ν) (b : Nat.Primes → σ → σ ⊕ ν), matrixDet_3 x v I ≠ 0 → (∀ q, matrixDet_3 x v (b q) ≠ 0) →
      logMatrixDet z x v I b ≤ E

end Arithmetic.IntegerPointCounting.FramesImpl
