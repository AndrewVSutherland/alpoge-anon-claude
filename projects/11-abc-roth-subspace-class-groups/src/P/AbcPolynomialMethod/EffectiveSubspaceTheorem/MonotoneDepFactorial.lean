import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeCharPCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.MvPolynomialDep
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.DepSubfield
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.WittVectorConstantCoeff
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.SumMemUnfold
import P.AbcPolynomialMethod.ExplicitRoth.FactorialMulLeMul

namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
theorem factorialInProof_5 : PrimeCharPCondition_104 := by
  intro m N p _ hp K _ _ Q γ h₀ h₁ h₂
  have e : ExplicitBounds.RothTheorem.explicitBoundsRothTheorem (2 * (m + 1 - 1)) N = (N + 2 * m + 4) ^ (4 * m + 2) := by
    rw [show 4 * m + 2 = 2 * (2 * m) + 2 by ring]
    rfl
  obtain ⟨h, δ, a, b, c, f⟩ :=
    ExplicitBounds.RothTheorem.factorialMulLeMul (m + 1) N p m.succ_pos (e ▸ hp) K Q γ h₀ h₁ h₂
  refine ⟨h, δ, a, b, e ▸ c, ?_⟩
  convert f using 2
  push_cast
  ring

theorem monotoneDepFactorial : PrimeCharPCondition_85 := monotoneDep_5 factorialInProof_5 mvPolynomialCoeff_11
    depSubfield_8 wittVectorConstantCoeff_4 sumMemUnfold_2

end ExplicitBounds.SubspaceTheorem

