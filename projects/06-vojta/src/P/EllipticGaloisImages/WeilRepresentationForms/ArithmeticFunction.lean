module

public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RangeArithmeticFunctionCondition
public import P.EllipticGaloisImages.WeilRepresentationForms.RangeEqZero
public import P.EllipticGaloisImages.WeilRepresentationForms.MatrixLeCard
public import P.EllipticGaloisImages.WeilRepresentationForms.RangeLeMax

@[expose] public section

namespace Corollaries

theorem corollariesInProof_119 : FiniteDimensionalDualCondition := by
  intro V _ _ _ c₀ c w hw hsum m₁ k hk
  exact NcardVolumeCondition.rangeEqZero_4 c₀ c hw hsum m₁ hk

theorem matrixSpecialLinearGroup_3 : MatrixUnivCondition_3 := by
  intro F _ _ _ f hf t
  exact Matrix.SpecialLinearGroup.matrixLeCard_9 f hf t

theorem arithmeticFunction_2 : RangeArithmeticFunctionCondition := by
  intro b hb M
  exact ArithmeticFunction.rangeLeLog_8 hb M

end Corollaries
