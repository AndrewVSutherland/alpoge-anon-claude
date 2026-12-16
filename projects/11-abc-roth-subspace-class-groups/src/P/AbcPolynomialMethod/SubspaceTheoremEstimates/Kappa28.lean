import P.AbcPolynomialMethod.SubspaceTheoremEstimates.SqrtDiscr2
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Ideal
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.HsmulHbasic
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
def kappa28 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa23 kappa25 kappa26 kappa27

def ComputableCondition_39 : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa28 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

end ExplicitBounds.SubspaceTheorem
