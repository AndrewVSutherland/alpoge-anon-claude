import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.MordellLangCurves.ExplicitConstantsForm
import P.TranscendenceValuations.BoundedComplexityLifts.ILeIterateOfLe
import P.TranscendenceValuations.MordellLangCurves.CoeMkSubsetAdjoin
import P.TranscendenceValuations.MordellLangCurves.FoundationsLemmas
import P.TranscendenceValuations.UltraproductPlaces.Trans
import P.TranscendenceValuations.MordellLangCurves.Cone
import P.TranscendenceValuations.MordellLangCurves.MvPolynomial2
import P.TranscendenceValuations.MordellLangCurves.AddSubmonoidSquarefreeCondition
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights GrpLeadingCoeffNeZeroTheory EffectiveEliminationInputs.EffectiveForm
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace BoundedComplexity

def matrixInProof_9 {σ : Type} (g : ℕ) (P : MvPolynomial σ AlgebraicClosureCarrier) : Prop := P.totalDegree ≤ g ∧ ∀ m, matrixInProof_2 g (P.coeff m)
def IdealSpanCondition_3 {σ : Type} (g : ℕ) (I : Ideal (MvPolynomial σ AlgebraicClosureCarrier)) : Prop := I = Ideal.span {P ∈ I | matrixInProof_9 g P}
def IdealSpanCondition_6 {σ k : Type} [Field k] (g : ℕ) (I : Ideal (MvPolynomial σ k)) : Prop := I = Ideal.span {P ∈ I | P.totalDegree ≤ g}
def matrixInProof_16 {Ω τ : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] (y : τ → Ω) (g : ℕ) (a : Ω) : Prop :=
  ∃ P : MvPolynomial (Option τ) AlgebraicClosureCarrier, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval (fun o => o.elim a y) P = 0
section
variable {σ K K' : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [Field K'] [Algebra AlgebraicClosureCarrier K'] (g : ℕ)
def MatrixSymCondition [Fintype σ] (a : σ → K) : Prop := card σ ≤ g ∧ IdealSpanCondition_3 g (colLeSpan AlgebraicClosureCarrier a)
def subringInProof_41 (w : σ → K) (a : K) : Prop := ∃ p q, matrixInProof_9 g p ∧ matrixInProof_9 g q ∧ aeval w q ≠ 0 ∧ aeval w q * a = aeval w p
def subringInProof_5 (z : σ → K) (z' : σ → K') : Prop := ∀ P, matrixInProof_9 g P → (aeval z P = 0 ↔ aeval z' P = 0)
def logDet (S : Set (σ → K)) : Prop := ∀ z z', subringInProof_5 g z z' → z ∈ S → z' ∈ S
def subgroupInProof_4 (p : Ideal (MvPolynomial σ AlgebraicClosureCarrier)) (z : σ → K) : Prop := p ≤ colLeSpan AlgebraicClosureCarrier z ∧ ∀ P, matrixInProof_9 g P → aeval z P = 0 → P ∈ p
end
def gam {ι : Type} [Fintype ι] (a : ι → AlgebraicClosureCarrier) : ℝ≥0∞ := ENNReal.ofReal (affineHeightImpl a)
section
end

end BoundedComplexity
