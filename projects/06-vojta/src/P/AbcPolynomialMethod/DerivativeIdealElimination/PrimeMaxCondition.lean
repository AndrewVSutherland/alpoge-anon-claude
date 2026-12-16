module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
public import P.AbcPolynomialMethod.DerivativeIdealElimination.SupportLeCard

@[expose] public section

namespace Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

def PrimeMaxCondition_3 : Prop :=
  ∀ (S N₁ p : ℕ) [Fact p.Prime], maxInProof_25 S N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : idealMvPowerSeries K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleDep_2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ maxInProof_25 S N₁ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q

end Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl
