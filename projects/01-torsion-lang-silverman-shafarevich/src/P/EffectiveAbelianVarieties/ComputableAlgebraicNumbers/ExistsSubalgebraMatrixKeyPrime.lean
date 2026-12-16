import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.SatOfEq
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.ExistsPrimcodableAlgebraicNumbers

theorem AlgebraicNumberSetting.existsSubalgebraMatrixKeyPrime [Primcodable AlgebraicNumberSetting.AlgebraicNumbers] (add : Computable₂ fun a b : AlgebraicNumberSetting.AlgebraicNumbers => a + b)
    (mul : Computable₂ fun a b : AlgebraicNumberSetting.AlgebraicNumbers => a * b) : ∃ e, AlgebraicNumberSetting.ComputableAlgebraicNumbersSatData e := by
  have : ComputableAlgebraicNumbers.affineHeightIdeal.PrimcodableAlgebraicNumbersClass := ⟨add, mul⟩
  obtain ⟨e, he⟩ := ComputableAlgebraicNumbers.unionEqNumberField ComputableAlgebraicNumbers.keyPrime ComputableAlgebraicNumbers.matrixIdentityAlgebraicNumbers
  exact ⟨e, ComputableAlgebraicNumbers.EffectiveFormImpl.satOfEq (by first | exact he | exact ⟨add, mul, ComputableAlgebraicNumbers.matrixIdentityAlgebraicNumbers, he⟩)⟩
