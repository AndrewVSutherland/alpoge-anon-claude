import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelThetaBounds.ThetaNullValues.SubIffHscalarCondition
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof DerivationMvPolynomialCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ContainsSpecialLinearMulIdentity : Prop := ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 0 R₀ ∧
  ∀ Y mulIdentity : ℕ, 2 ≤ Y → 0 < mulIdentity → mulIdentity ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ mulIdentity
def ContainsSpecialLinearNumberField_6 : Prop := ∀ R₀ : ℕ, SiegelOptimalBounds.ContainsSpecialLinearImpl R₀ → ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 0 R₀ ∧
  ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p

end SiegelModularVarieties.GaloisOrbitLemmas
