import P.MumfordTateHeights.EffectiveLieBounds.ElimCardContainsSpecialLinear
import P.FaltingsHeightBounds.SiegelReductionConstants.PolynomialIdentity
import P.SiegelThetaBounds.IntegralClosureBounds.WithReducibleRepeat
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open SiegelModularVarieties
theorem existsValuationSubringMatrix : submoduleInProof_154 := fun g R₀ hR hg => by
  have := N.polynomialIdentityPos g
  refine ⟨1 / N.polynomialIdentity g, ?_, by positivity, fun τ h => (N.existsArithmeticAction τ h).imp fun _ => N.polynomialIdentity_44⟩
  rw [one_div, inv_inv]
  exact_mod_cast (Nat.le_mul_of_pos_left _ (by norm_num)).trans (SiegelOptimalBounds.G.mulBoundInProof_14 hR hg)
end OptimalSubvarieties.EffectiveLieBounds
