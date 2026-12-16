import P.TranscendenceValuations.FunctionFieldHeights.CoeMkSubsetAdjoin
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField Filter FunctionFieldHeights ENNReal
noncomputable section

def ValuationSubringSubalgebraCondition : Prop := ∀ (S : EvenAevalIdentityValuationData AlgebraicClosureCarrier) (Ω : Type) [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [IsAlgClosed Ω] (T : SubringAppAlgCoeMkData S Ω) (c : ℕ),
  T.ValuationSubringOverCondition_7 c → ∀ e₀ θ J₀, ∃ J ≥ J₀, ∃ β u₀, ∀ u ≥ u₀, T.SubmoduleLiftCondition u β → ∃ (n : ℕ) (g : T.polynomialMvPolynomial_6 u), 0 < n ∧ g ≠ 0 ∧
    (g : Ω) ∈ T.A u n ∧ ∀ v, T.ValuationCondition u J e₀ θ v → v.WithTopCondition g (θ * n : ℕ)
