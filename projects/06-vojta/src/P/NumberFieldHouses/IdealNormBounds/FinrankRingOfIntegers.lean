import P.NumberFieldHouses.IdealNormBounds.FinrankIdeal

noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularFormCard

theorem finrankRingOfIntegers : ArithmeticConditionCondition_31 := by
  intro hunitInProof_4 hunitInProof_6 hRootInProof_3 argumentInProof_6 hDerivativeIdentity_7 F _ _ r hr X hClosedBallMembership hX1 hw
  have hB : (0 : ℝ) ≤ 3 * (finrank ℚ F : ℝ) + 1 := by positivity
  obtain ⟨a, c, hc, hac, toAffinePoint, boundedDegreePolynomial, bbImpl, hnc, hgcd⟩ := hunitInProof_4 F X (3 * (finrank ℚ F : ℝ) + 1) hB hw
  have hcF : (c : F) ≠ 0 := fun h => hc (RingOfIntegers.coe_injective (by simpa using h))
  have haF : (a : F) ≠ 0 := by rw [hac]; exact mul_ne_zero hClosedBallMembership hcF
  have ha : a ≠ 0 := fun h => haF (by simp [h])
  have hbF : ((c - a : 𝓞 F) : F) ≠ 0 := by
    have e : ((c - a : 𝓞 F) : F) = (1 - X) * (c : F) := by
      first
        | (push_cast; rw [hac]; ring)
        | (simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at hac ⊢; rw [hac]; ring)
    rw [e]; exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hX1)) hcF
  have hb : c - a ≠ 0 := fun h => hbF (by simp [h])
  have hMulDivCancelRightIdentity : (a : F) / c = X := by rw [hac, mul_div_cancel_right₀ _ hcF]
  have hradImpl := hunitInProof_6 F a c ha hc hb
  rw [hMulDivCancelRightIdentity] at hradImpl
  obtain ⟨arithmeticActionDistBound, sumLeMul, a₂, hna, hSingleIdentity_21, singleIdentity, hSingleIdentity_24, hSingleIdentity_22⟩ := hRootInProof_3 F r hr a ha
  obtain ⟨ub, nb, b₂, hnb, oneLeNorm, evalIdentity, hTuple, hHouse_14⟩ := hRootInProof_3 F r hr (c - a) hb
  obtain ⟨submoduleInProof_54, hSubmodule_37, c₂, hAlgebraMapIdentity_26, semiconjByMatrix, polynomialEqMvPolynomial, subgroupSubmoduleSubgroup, hSubmodule_17⟩ := hRootInProof_3 F r hr c hc
  obtain ⟨ζ, α, mulBoundInProof, hsa, eα, na1, na2, hMulBound_73⟩ := argumentInProof_6 F r (by omega) a ha
  obtain ⟨ξ, β, constantCoeffEqAdd, hsbImpl, eβ, hMatIdentity_2, hRingOfIntegers_3, hPowBoundIdentity_7⟩ := argumentInProof_6 F r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, mulBoundInProof_3, hLogBound_16, hFinrankBound⟩ := hDerivativeIdentity_7 F a c hc
  refine ⟨⟨a, c, arithmeticActionDistBound, ub, submoduleInProof_54, sumLeMul, nb, hSubmodule_37, a₂, b₂, c₂, ζ, α, ξ, β, mulBoundInProof, constantCoeffEqAdd, s₀, t₀, M₀,
    singleIdentity, evalIdentity, polynomialEqMvPolynomial, eα, eβ, mulBoundInProof_3, hc, ⟨hna, hnb, hAlgebraMapIdentity_26, hsa, hsbImpl, hM⟩⟩, ?_⟩
  exact
    { hX := hac
      ha := ha
      hb := hb
      toAffinePoint := toAffinePoint
      boundedDegreePolynomial := boundedDegreePolynomial
      bbImpl := bbImpl
      notBallCountable := hnc
      gcd := hgcd
      idealMembership := by linarith
      mulBoundInProof := ⟨hSingleIdentity_21, hSingleIdentity_24, hSingleIdentity_22⟩
      constantCoeffEqAdd := ⟨oneLeNorm, hTuple, hHouse_14⟩
      sc := ⟨semiconjByMatrix, subgroupSubmoduleSubgroup, hSubmodule_17⟩
      mulBoundInProof_39 := ⟨na1, na2, hMulBound_73⟩
      finrankInProof_3 := ⟨hMatIdentity_2, hRingOfIntegers_3, hPowBoundIdentity_7⟩
      hLogBound_16 := hLogBound_16
      hFinrankBound := hFinrankBound }

end Arithmetic.F
