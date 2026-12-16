import P.EffectiveAbelianVarieties.CanonicalHeightBasics.ArithmeticAbelianHeightsDualData2
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.CanonicalHeights
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.EquivFin
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.CanonicalHeights2
import P.EffectiveVojtaInequality.HeightBounds.SizeTwoPos
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Sound
import P.TranscendenceValuations.NumberFieldDescent.MulMemOfReal
import P.EffectiveAbelianVarieties.UniformTorsionBounds.TorsionConjecture
import P.FaltingsHeightBounds.SmoothPlaceValuations.CoordBlowupChartRing
import P.FaltingsHeightBounds.SmoothModels.BaseChange
set_option autoImplicit false

namespace CanonicalHeights.Poly
open Arithmetic.AckermannBounds.AckDualTheory

theorem subMembership : P.AddLtAckCoeffNeZeroTheory.PrimesPminLogPminData := ⟨(existsLogCard · 0), _, _, mulGt_28, fun g => ⟨valuePos_15 g 0,
  (((by decide : Even 8).mul_right _).mul_right _), Dvd.intro_left _ rfl,
  (Nat.add_le_add_right (Nat.le_add_left _ _) 1).trans (factorialLeAck g 0 0)⟩⟩

theorem polyInProof_5 : ArithmeticAbelianHeightsDualData where
  arithmeticAbelianHeights_61 := Arithmetic.AbelianHeights.Dual.elimInl_8
  arithmeticAbelianHeights_53 := dualInProof_15
  arithmeticAbelianHeights_49 := dualInProof_8
  arithmeticAbelianHeights_28 := Arithmetic.AckermannBounds.AckDualTheory.existsFieldFunctionField
  arithmeticAbelianHeights_54 := dualInProof_16
  arithmeticAbelianHeights_65 := dualInProof_18
  arithmeticAbelianHeights_69 := dualInProof_22
  arithmeticAbelianHeights_38 := dualInProof_3
  arithmeticAbelianHeights_80 := Arithmetic.AbelianHeights.Dual.kerFinProdFinEquiv
  arithmeticAbelianHeights_57 := Arithmetic.AbelianHeights.Dual.isoLin
  arithmeticAbelianHeights_83 := dualInProof_11
  arithmeticAbelianHeights_92 := dualInProof_12
  arithmeticAbelianHeights_77 := Arithmetic.AbelianHeights.Dual.expPoints
  arithmeticAbelianHeights_176 := Arithmetic.AbelianHeights.Neron.letIToAlgebra_3
  arithmeticAbelianHeights_168 := hunderLHindepHspan
  arithmeticAbelianHeights_226 := Arithmetic.AckermannBounds.FreeRingAckTheory.hgenCoeff_2
  torsionPoints_6 := TorsionPoints.torsionPointsHImageDisjoint
  torsionPoints_8 := TorsionPoints.relSpanIdentity_2
  torsionPoints_7 := TorsionPoints.polynomialIdentityCardDistinct
  torsionPoints_12 := TorsionPoints.spanIdentityIsHomogeneous
  torsionPoints_5 := TorsionPoints.ackBoundValuationIdentity
  torsionPoints_13 := TorsionPoints.isHomogeneousTorsionPoints
  primeCharP := subMembership
  dualInProof_48 := CanonicalHeights.P.canonicalHeights_8 SmallPointsDescentNumberField.mulMemOfReal supportMonomial_27 yPairCondition canonicalHeightsCanonicalHeights_2 canonicalHeightsCardCondition_2 canonicalHeightsCanonicalHeights

theorem canonicalHeightsPoly_3 : LangSilverman := canonicalHeightsOneNeZero (cardMembership polyInProof_5 TorsionPoints.uniformGaloisIsogenyBounds)
theorem canonicalHeightsPoly_4 : ForAllDataDimCondition_2 := matrixIdentityDen (cardMembership polyInProof_5 TorsionPoints.uniformGaloisIsogenyBounds)
theorem completionIdentity : HeightGap := canonOverSpec (cardMembership polyInProof_5 TorsionPoints.uniformGaloisIsogenyBounds)
theorem canonicalHeightsPoly : ForAllDataRationalPointCondition := regCanon (cardMembership polyInProof_5 TorsionPoints.uniformGaloisIsogenyBounds)
theorem canonicalHeightLawsAndExistence : CanonicalHeightLawsAndExistence := ⟨fun K _ A m c P => ⟨(impIntermediateField (cardMembership polyInProof_5 TorsionPoints.uniformGaloisIsogenyBounds) K A m c).1 P,
  (impIntermediateField (cardMembership polyInProof_5 TorsionPoints.uniformGaloisIsogenyBounds) K A m c).2.2 P⟩, P.equivFinInProof_2 Arithmetic.AbelianHeights.coneCondition_11 allVarietiesOccurInFamilies⟩
theorem logHeightIdentity_7 : NumberFieldFinrankCondition_21 :=
  P.canonicalHeights_9 AbelianSetting.abelianVarietyFactsAndExamples ⟨_, ((AbelianSetting.soundGood.2 _ _).1 PosDefIsUnitTheory.sizeGt).2.2.1⟩

end CanonicalHeights.Poly
