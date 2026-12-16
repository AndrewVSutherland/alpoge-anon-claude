import P.FunctionFieldValuations.UltraproductFunctionFields.FunctionFieldCastInvNat

noncomputable section
namespace Arithmetic.FunctionFieldValuations.SubringMapsCondition
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve SmoothCurve.NodalFamilyLemmas SmoothCurve.FamilyHeightBounds
open CastInvNatKaehlerDifferentialTheory

theorem reduceSize (h : GeneralPositionValuationData) : NumberFieldFinrankCondition_17 := by
  intro K L _ _ _ _ Φ d S W U hW differentiableOnIdentity
  obtain ⟨γ, g⟩ := h.generalPosition_3 K L Φ d S
  obtain ⟨τ, c⟩ := h.valuationInProof_36 K L Φ d S W hW
  obtain ⟨y, n, -, e⟩ := c U fun a => (differentiableOnIdentity a).2
  obtain ⟨m, hm, V, s, elimInrGt, u, r⟩ := Φ.ample ⊤ y trivial
  obtain ⟨v, hvImpl⟩ := ex (isUnitIdentity n.1 u).2.1
  refine ⟨m, hm, v * γ y ^ m, γ y, size g n, by rw [map_mul, valuationEqOne_39 n u hvImpl, one_mul, map_pow], fun U' c' => ?_⟩
  obtain ⟨z, n', sp, -⟩ := c U' c'
  refine ⟨γ z, size g n', ?_⟩
  have w := mul hvImpl (pow ((g y n.1).2.1 z n'.1) m)
  rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (valueNeZero_92 (bGt _).2.1 y))] at w
  have := (U'.valuation_le_one_iff _).2 (coeffMemE (n'.2 _ (r z (sp.mem_open V.2 (e differentiableOnIdentity ▸ elimInrGt))).1) w)
  rwa [div_pow, ← mul_div_assoc, map_div₀, map_pow,
    div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using (g z n'.1).1)) _)] at this

end Arithmetic.FunctionFieldValuations.SubringMapsCondition
