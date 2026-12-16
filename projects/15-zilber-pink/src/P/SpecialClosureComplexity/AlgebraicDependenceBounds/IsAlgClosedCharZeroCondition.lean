import P.SpecialClosureComplexity.AlgebraicDependenceBounds.TraceEqZero
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SubfieldIntermediateFieldCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H
open MvPolynomial W
open BaseChangeLmulCharpolyBaseChangeTheory (subringInProof_16)

def LogCondition_5 : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ : Type) [Fintype κ] ω (j : Fin e → κ) o o' q (Q w : ℕ) (B : ℝ), Fintype.card κ ≤ n →
  endInProof_3 ω j o o' q Q w B → ∃ d, d ≠ 0 ∧ PowLePowRightOneLeTwoCondition ((Q + B + 2) ^ c) d ∧ submoduleInProof_23 q (ω ∘ j) ((Q + B + 2) ^ c) w (d * (ω o / ω o'))
def IsAlgClosedCharZeroCondition_8 : Prop := ∀ e, ∃ c, SubfieldIntermediateFieldCondition e c

end PureShimura.AlgebraicCoordinates.H
