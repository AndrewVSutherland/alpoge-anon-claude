import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.LogHeightIdentity
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.ArithmeticAbelianHeightsDualData
import P.EffectiveAbelianVarieties.DerivationValuationBounds.SmoothMultipliersCardCondition
import P.EffectiveAbelianVarieties.LangSilvermanBound.SoundGood
import P.EffectiveAbelianVarieties.LangSilvermanBound.IsDenseSubmoduleCondition
set_option autoImplicit false

namespace CanonicalHeights.submoduleCompletion
open Arithmetic.AckermannBounds.CharZeroModelCondition_8 ExplicitAbelianVarieties.RelativeFormImpl

theorem polyInProof_5 : ArithmeticAbelianHeightsDualData where
  arithmeticAbelianHeights_61 := Poly.polyInProof_5.arithmeticAbelianHeights_61
  arithmeticAbelianHeights_53 := Poly.polyInProof_5.arithmeticAbelianHeights_53
  arithmeticAbelianHeights_49 := Poly.polyInProof_5.arithmeticAbelianHeights_49
  arithmeticAbelianHeights_28 := Poly.polyInProof_5.arithmeticAbelianHeights_28
  arithmeticAbelianHeights_54 := Poly.polyInProof_5.arithmeticAbelianHeights_54
  arithmeticAbelianHeights_65 := Poly.polyInProof_5.arithmeticAbelianHeights_65
  arithmeticAbelianHeights_69 := Poly.polyInProof_5.arithmeticAbelianHeights_69
  arithmeticAbelianHeights_38 := Poly.polyInProof_5.arithmeticAbelianHeights_38
  arithmeticAbelianHeights_80 := Poly.polyInProof_5.arithmeticAbelianHeights_80
  arithmeticAbelianHeights_57 := Poly.polyInProof_5.arithmeticAbelianHeights_57
  arithmeticAbelianHeights_83 := Poly.polyInProof_5.arithmeticAbelianHeights_83
  arithmeticAbelianHeights_92 := Poly.polyInProof_5.arithmeticAbelianHeights_92
  arithmeticAbelianHeights_77 := Poly.polyInProof_5.arithmeticAbelianHeights_77
  arithmeticAbelianHeights_224 := locInProof_2.freeRingFilterCondition
  torsionPoints_6 := Poly.polyInProof_5.torsionPoints_6
  torsionPoints_8 := Poly.polyInProof_5.torsionPoints_8
  torsionPoints_7 := Poly.polyInProof_5.torsionPoints_7
  torsionPoints_12 := Poly.polyInProof_5.torsionPoints_12
  torsionPoints_5 := Poly.polyInProof_5.torsionPoints_5
  torsionPoints_13 := Poly.polyInProof_5.torsionPoints_13
  dualInProof_48 := Poly.polyInProof_5.dualInProof_48
  primeCharP := Poly.polyInProof_5.primeCharP
  relativeForm_5 := evalEqUniv_2.fourNeZeroFwd
  relativeFormAvoidsCenters := evalEqUniv_2.clear
  relativeForm_4 := evalEqUniv_2.dependentValuationIdentity
  relativeForm_2 := evalEqUniv_2.elimValuationIdentity
  relativeForm_3 := evalEqUniv_2.avoidsCenters_2 evalEqUniv_2.clear
  dualInProof_73 := ExplicitAbelianVarieties.rootInfinitePlace

theorem _root_.CanonicalHeights.Poly.canonicalHeightsPoly_2 : Poly.OverGround :=
  relSpanIdentity polyInProof_5 (fun _ _ _ _ _ _ _ _ _ _ _ _ c g _ _ r s => c.heightBelowDim locInProof_2 g r s) Poly.completionIdentity

end CanonicalHeights.submoduleCompletion
