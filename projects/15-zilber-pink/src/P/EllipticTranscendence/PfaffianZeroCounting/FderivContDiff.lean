import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MaxSynthPendingDepthDifferentiableTheory

open Filter Topology

noncomputable section

def iteratedTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iteratedTower k x

abbrev submoduleInProof_4 (ι : Type) : Type := (ι → ℝ) → ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def W (L : List (submoduleInProof_4 ι)) : Submodule ℝ (submoduleInProof_4 ι) :=
  Submodule.span ℝ ({1} ∪ Set.range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L})

def pderivEqTotalDegree (j : ι) (f : submoduleInProof_4 ι) : submoduleInProof_4 ι := fun x => fderiv ℝ f x (Pi.single j 1)

def MvPolynomialReflMoveIntegerCases (α : ℕ) : List (submoduleInProof_4 ι) → Prop
  | [] => True
  | φ :: L => MvPolynomialReflMoveIntegerCases α L ∧ (∀ k : ℕ, ContDiff ℝ k φ) ∧ ∀ j, pderivEqTotalDegree j φ ∈ W (φ :: L) ^ α

def CardCondition_63 (S : ℕ) (L : List (submoduleInProof_4 ι)) : Prop := 16 ≤ S ∧ Fintype.card ι + L.length ≤ S ∧ MvPolynomialReflMoveIntegerCases S L

def CoeffEvalCondition (H : ι → submoduleInProof_4 ι) (p : ι → ℝ) : Prop := ∀ ξ : ι → ℝ, (∀ i, fderiv ℝ (H i) p ξ = 0) → ξ = 0

def subsemiringDep (g : submoduleInProof_4 ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → ι → MvPolynomial (Fin 2) ℝ, (∀ l l', H l l' ≠ 0) → ∀ᶠ x in 𝓝 p, g x = 0 →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, MvPolynomial.eval ![x l, x l'] (H l l') = 0) → x = p

def NormedAddCommGroupNormedSpace_4 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (submoduleInProof_4 ι)) (H : ι → submoduleInProof_4 ι) (P : Finset (ι → ℝ)), CardCondition_63 S L →
    (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ CoeffEvalCondition H p) → P.card ≤ iteratedTower 3 S

def BinaryPolynomialTopCondition : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (submoduleInProof_4 ι)) (g : submoduleInProof_4 ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), CardCondition_63 S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ subsemiringDep g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ iteratedTower (Λ.card + 12) S * T ^ (1 / (S : ℝ))

end

end MaxSynthPendingDepthDifferentiableTheory
