import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.KeyPrime
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.UnpairGetDEqDefault
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.UnionEqNumberField
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.SpanUnivIffAlgebraicNumbers
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.ValuationIdentityEqSpec

namespace ComputableAlgebraicNumbers

theorem existsPrimcodableAlgebraicNumbers_3 : ∃ (_ : Primcodable AlgebraicNumbers) (_ : affineHeightIdeal.PrimcodableAlgebraicNumbersClass) (e : primeAlgebraicNumbers) (ε : AlgebraicNumbers →+* ℂ),
    EffectiveFormImpl e ∧ EncArrTopEncData ε := by
  obtain ⟨_, h⟩ := existsPrimcodableAlgebraicNumbers_4 keyPrime
  obtain ⟨e, he⟩ := unionEqNumberField keyPrime matrixIdentityAlgebraicNumbers
  obtain ⟨ε, hε⟩ := strictMonoEqValuation
  exact ⟨_, h, e, ε, ⟨h.add, h.mul, matrixIdentityAlgebraicNumbers, he⟩, hε⟩

end ComputableAlgebraicNumbers
