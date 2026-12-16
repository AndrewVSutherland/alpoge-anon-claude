import P.ArithmeticHyperbolicity.BirationalValuations.SizeBound

namespace Arithmetic.BombieriLang

theorem algebraicClosureInProof_12 : ArithmeticCondition_119 := by
  intro hR k K _ _ _ _ O E p τ T hk hτ
  exact ZeroLtIffInvLeOneTheory.valuationStrictBound_12 (L := AlgebraicClosure K) hR O E τ T hk hτ

end Arithmetic.BombieriLang
