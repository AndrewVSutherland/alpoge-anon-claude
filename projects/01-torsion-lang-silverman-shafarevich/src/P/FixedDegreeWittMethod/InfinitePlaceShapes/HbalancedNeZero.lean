import P.FixedDegreeWittMethod.InfinitePlaceShapes.ArithmeticFixedDegreeCondition3

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.V.GrowthSteps Arithmetic.RelativeForm
open Arithmetic.One (AbsoluteValueMatrixCondition)

theorem hbalancedNeZero (hq : MatrixRelativeInequalityAtCondition) (hf : NumberFieldInfinitePlaceCondition_6)
    (hm : ArithmeticFixedDegreeCondition_18) (hc : CardShiftConditionCondition) (hs : ArithmeticFixedDegreeCondition_21) (hp : ArithmeticFixedDegreeCondition_6) :
    CardConditionLenConditionCondition := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK hbalanced hTSubsetIcc hKW
    hθ hT hTotalDegreeLeG hL isIntegralInProof_181 hJImpl hx hsvImpl
  have hx0 := isIntegralInProof_181.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have hLeTransIdentity_106 : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, infinitePlaceInProof, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J hLeTransIdentity_106 hTotalDegreeLeG hJImpl) hx
  have hΦ := hf F _ K D W x J u infinitePlaceInProof κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 isIntegralInProof_181.dual hΦ hsvImpl
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u infinitePlaceInProof κ₁ S ν L hk hs0 hK hbalanced
    hTSubsetIcc hKW hθ hT hTotalDegreeLeG hL isIntegralInProof_181 hJImpl hx hsvImpl (hq F s r g 𝓛 c x V A hL (by omega) isIntegralInProof_181) hk' hν hL'

end Arithmetic.FixedDegree
