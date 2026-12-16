import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition3

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NeIffEvalMvPolynomialTheory
open MvPolynomial Metric

def SubgroupAlgebraicIndependent : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) (P Q : MvPolynomial σ ℂ), ContainsSpecialLinearImpl R → ElimCardValuationSubringCondition R S →
  ¬ {z | ∃ b, S b ∧ eval b Q ≠ 0 ∧ z * eval b Q = eval b P}.Countable →
  ∃ c : ℂ → σ → ℂ, DifferentiableOn ℂ c (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, S (c t)) ∧ eval (c 0) Q ≠ 0 ∧
    deriv (fun t => eval (c t) P / eval (c t) Q) 0 ≠ 0
def BallCondition_6 : Prop := EvalMvPolynomialCondition_2 → LieCardCondition

end PureShimuraBounds.NeIffEvalMvPolynomialTheory
