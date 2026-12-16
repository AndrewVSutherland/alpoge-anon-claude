import Mathlib
import P.PureShimuraVarieties.SymplecticEmbeddings.FreeAlgebraN

set_option autoImplicit false

namespace PureShimura.BinaryPolynomialImpl

theorem binaryPolynomial_13 (S : EvenAevalIdentityValuationData) : FullConditionSubmonoidCondition S := by
  intro hclosedInProof hE hC hA D U₀ hInrIdentity
  obtain ⟨sumEqCard_3, hcs⟩ := hclosedInProof D
  obtain ⟨ce, hce⟩ := hE D
  obtain ⟨cc, hcc⟩ := hC D U₀ hInrIdentity
  obtain ⟨caImpl, hca⟩ := hA D U₀ hInrIdentity
  refine ⟨cc + ce + caImpl, fun y hy k η hinImpl hAddNonneg_2 => ?_⟩
  obtain ⟨⟨𝔢, U, hdec⟩, -, -, bIdentity_56⟩ := hcs y hinImpl.1
  obtain ⟨N, hN, hNle⟩ := hcc y hy k η hinImpl hAddNonneg_2
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 hinImpl hAddNonneg_2 hdec.1
  obtain ⟨N'', hNLeM, hNInProof_11⟩ := hca y hy k η hinImpl hAddNonneg_2 U 𝔢 hdec
  refine ⟨N * N' * N'', (bIdentity_56 𝔢 U hdec).2.2 N N' N'' hN hN' hNLeM, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := hAddNonneg_2.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul hNle hN'le (by positivity) (pow_nonneg hX _)) hNInProof_11 (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))

end PureShimura.BinaryPolynomialImpl
