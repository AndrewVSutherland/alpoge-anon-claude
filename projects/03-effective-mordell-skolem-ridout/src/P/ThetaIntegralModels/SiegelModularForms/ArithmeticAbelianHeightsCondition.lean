module
public import P.ThetaIntegralModels.ThetaConstants.Preimage
public import P.ThetaIntegralModels.ThetaConstants.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

def SubalgebraOpensSubmoduleCondition (g M : ℕ) : Prop :=
  ∃ s : Finset (subalgebraOpens g), (subalgebraSubalgebraOpens g M : Set (subalgebraOpens g)) =
    Submodule.span (Algebra.adjoin ℚ (Set.range (expInProof_5 (g := g) M))) (s : Set (subalgebraOpens g))

def TrdegCardCondition (g M : ℕ) : Prop :=
  Algebra.trdeg ℚ (subalgebraSubalgebraOpens g M) ≤ Fintype.card (arithmeticAbelianHeights_4 g)

def SubalgebraOpensRangeCondition (g M : ℕ) : Prop :=
  ∀ F ∈ subalgebraSubalgebraOpens g M, ∃ (D : ℕ) (G : ℕ → subalgebraOpens g),
    (∀ d, G d ∈ subalgebraSubalgebraOpens g M ∧ MatrixOpensCondition d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

def SubalgebraOpensOpensCondition (g M : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (k T : ℕ) (F : ι → subalgebraOpens g) (P : subalgebraOpens g),
    (∀ i, F i ∈ subalgebraSubalgebraOpens g M ∧ MatrixOpensCondition k (F i)) → 0 < k → P ∈ subalgebraSubalgebraOpens g M →
    MatrixOpensCondition (k * T) P → (∃ C : ℝ, ∀ x : opensInProof g, ‖P.1 x‖ ≤ C * ‖fun i => (F i).1 x‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial ι ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (Q (m - j)) * P ^ j = 0

def SubalgebraOpensLinearIndependent (g M : ℕ) : Prop :=
  ∀ (ι : Type) (F : ι → subalgebraOpens g), (∀ i, F i ∈ subalgebraSubalgebraOpens g M) →
    LinearIndependent (IntermediateField.adjoin ℚ {expInProof_7 M}) F → LinearIndependent ℂ F

def ArithmeticAbelianHeightsCondition_20 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
    SubalgebraOpensSubmoduleCondition g M ∧ TrdegCardCondition g M ∧ SubalgebraOpensRangeCondition g M ∧ SubalgebraOpensOpensCondition g M ∧
      SubalgebraOpensLinearIndependent g M

def ArithmeticAbelianHeightsCondition_25 (g M : ℕ) : Prop :=
  SubalgebraOpensSubmoduleCondition g M ∧ TrdegCardCondition g M ∧ SubalgebraOpensRangeCondition g M ∧ SubalgebraOpensOpensCondition g M ∧
    SubalgebraOpensLinearIndependent g M

end Arithmetic.AbelianHeights
