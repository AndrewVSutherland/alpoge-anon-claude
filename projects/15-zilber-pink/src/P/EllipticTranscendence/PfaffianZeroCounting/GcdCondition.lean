import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.Smooth
import P.EllipticTranscendence.PfaffianZeroCounting.ExitAlg

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

noncomputable section

def sqrtInProof_3 (t : ℝ) : ℝ := 2 * t / (1 + Real.sqrt (1 + 4 * t ^ 2))
def sqrtInProof_4 (u : ℝ) : ℝ := (u + Real.sqrt (u ^ 2 + 4)) / 2
def sqrtInProof_5 (t u : ℝ) : ℂ := sqrtInProof_3 t + (3 / 4 + sqrtInProof_4 u) * Complex.I
def finSumFinEquivInProof {ι ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : ℂ := sqrtInProof_5 (x (e₁ n)) (x (e₂ n))

def GcdCondition_2 : Prop :=
  (∃ K : MaxSynthPendingDepthDifferentiableTheory.MvPolynomialSubringCondition 8, ∀ (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] (e₁ e₂ : ν → ι) (S : ℕ),
    Function.Injective (Sum.elim e₁ e₂) → 16 ≤ S → Fintype.card ι ≤ S →
      ∃ L : List (MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 ι), K.ok S L ∧ ∀ n,
        (fun x => (finSumFinEquivInProof e₁ e₂ x n).re) ∈ MaxSynthPendingDepthDifferentiableTheory.W L ∧ (fun x => (finSumFinEquivInProof e₁ e₂ x n).im) ∈ MaxSynthPendingDepthDifferentiableTheory.W L ∧
        (fun x => (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (finSumFinEquivInProof e₁ e₂ x n)).re) ∈ MaxSynthPendingDepthDifferentiableTheory.W L ^ 4 ∧
        (fun x => (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (finSumFinEquivInProof e₁ e₂ x n)).im) ∈ MaxSynthPendingDepthDifferentiableTheory.W L ^ 4) ∧
  Continuous (fun p : ℝ × ℝ => sqrtInProof_5 p.1 p.2) ∧ Function.Injective (fun p : ℝ × ℝ => sqrtInProof_5 p.1 p.2) ∧
  Set.range (fun p : ℝ × ℝ => sqrtInProof_5 p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im}

end

end ModularRelationBounds.K
