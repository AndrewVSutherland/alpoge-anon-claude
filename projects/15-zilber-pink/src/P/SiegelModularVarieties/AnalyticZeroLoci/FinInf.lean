import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TendstoUniformlyOnHasSum
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.submonoidCondition
open PureShimura.AutomorphicForms (cardEqT)

theorem finInf (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) : supportMonomialSubalgebraCondition_2 := fun D => by
  obtain ⟨c, u, injectiveIdentity, h⟩ := (AutomorphicForms.P.ackBound (M := 3) ⟨cn, L.continuousContinuous, L.comapIdentityConnectedComponentIn, L.lieInProof_3, addBound_2, L.canonicalHeights⟩ (AutomorphicForms.P.mvPolynomialEqSum (D := D))).sum
  obtain ⟨C, c', hC, -⟩ := (cn D).2.2.2.2
  refine ⟨c, fun γ => (1 + C) ^ c * u γ, injectiveIdentity.mul_left _, fun y hy γ => ?_⟩
  obtain ⟨a, b, d, -, e⟩ := hC _ (MonodromyFramework.AlgImpl.arithmeticActionMembership (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg γ.2) hy)
  have C0 : 0 ≤ 1 + C := add_nonneg zero_le_one ((norm_nonneg _).trans e)
  have k : cardEqT D (arithmeticAction γ.1 y) ≤ (1 + ‖y‖) * ((1 + C) * ((1 + ‖y‖) * (1 + ‖arithmeticAction γ.1 y‖))⁻¹) := by
    rw [mul_left_comm, mul_inv, mul_inv_cancel_left₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  refine (pow_le_pow_left₀ a.le k c).trans ?_
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h γ y hy) (pow_nonneg C0 _)) (by positivity)

end PureShimura.Z.submonoidCondition
