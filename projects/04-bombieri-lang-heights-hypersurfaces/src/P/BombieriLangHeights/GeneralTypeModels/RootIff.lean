import P.BombieriLangHeights.HeightTransferSites.AckGt
import P.BombieriLangHeights.GeneralTypeModels.HfHU
import P.BombieriLangHeights.GeneralTypeModels.DerivationIntermediateField
import P.BombieriLangHeights.GeneralTypeModels.Model
import P.BombieriLangHeights.GeneralTypeModels.PosSearchHeights
import P.BombieriLangHeights.GeneralTypeModels.HcaseExfalso
import P.BombieriLangHeights.GeneralTypeModels.IsGeneralTypePos
import P.BombieriLangHeights.GeneralTypeModels.FunctionField
import P.BombieriLangHeights.GeneralTypeModels.ArithmeticSchemeSetting
import P.BombieriLangHeights.GeneralTypeModels.IsRegularRingIsRegularRingIff
import P.BombieriLangHeights.GeneralTypeModels.HnormalLocalization
import P.BombieriLangHeights.GeneralTypeModels.IsFractionRingFiniteType
import P.BombieriLangHeights.GeneralTypeModels.SubringSumMem
import P.BombieriLangHeights.GeneralTypeModels.SubmoduleSpan
import P.BombieriLangHeights.GeneralTypeModels.PrimeSpectrumAsIdeal
import P.BombieriLangHeights.GeneralTypeModels.ModelCondition
import P.BombieriLangHeights.GeneralTypeModels.ArithmeticSchemeSetting2
import P.ArithmeticHyperbolicity.AnalyticStepProofs.IntegralFilter
import P.BombieriLangHeights.GeneralTypeModels.KerLiftAlgHomogeneousComponent
import P.BombieriLangHeights.SearchProcedures.BasisDerivation
import P.BombieriLangHeights.SearchProcedures.Derivation
import P.BombieriLangHeights.SearchProcedures.SearchProcedureValuationBound

namespace Arithmetic.ProjectiveHeights

open V.SchemeSetting SearchHeights

theorem level : Level := ackGt_30 transcendentalIsAlgebraicZero (le_refl 16)

theorem arithmeticProjectiveHeights : NumberFieldCharZeroCondition_6 :=
  getDCondition ofAlgebraMapEqSubsingleton basisDualBasis linearEquivOfBijective

theorem hnormalLocalizationSubmoduleSpan : IsGeneralTypeSearchHeightsCondition := hasTrdegBasis arithmeticSchemeSetting_3
  (arithmeticSchemeSetting_9 isRegularRingIsRegularRingIff hnormalLocalization isFractionRingFiniteType
    subringSumMem submoduleSpanInProof_14 primeSpectrumAsIdeal) arithmeticProjectiveHeights

theorem hyperbolicGtAck (h : BirationalImpl fun n => ack 9 (n + 1)) :
    (General ∧ Special ∧ Hyperbolic ∧ ToGrpAlgebraicCondition) ∧ FamGenCondition fun g => ack 21 (g + 5) := by
  obtain ⟨field, point, image⟩ := ackGt_23 transcendentalIsAlgebraicZero (by norm_num : 9 ≤ 16) le_rfl
    (intermediateFieldBasis _ (fun _ => ack_pos _ _) h)
  exact ⟨⟨fun g M X hM hX gen => field g M X hM hX fun _ => hnormalLocalizationSubmoduleSpan M X gen,
    fun g M hM F _ _ y hy => (point g M hM F y hy).imp_right fun ⟨X, a, b, c, d, e⟩ =>
      ⟨X, a, b, c, d, fun gen => e (hnormalLocalizationSubmoduleSpan M X gen)⟩,
    hcaseExfalso arithmeticProjectiveHeights (posHasTrdeg Hyperbolic.integralFilter arithmeticProjectiveHeights)
      (posSearchHeights Hyperbolic.integralFilter_3 arithmeticProjectiveHeights) _ point,
    image (dimInProof_8 searchProcedureValuationBound basisDualBasis) hnormalLocalizationSubmoduleSpan⟩, point⟩

theorem rootIff_2 : ∃ (M g : ℕ) (X : HeightTransfer.Site M), 0 < X.n ∧ M ≤ g ∧ X.CardNatAbsCondition g ∧ IsGeneralType ℚ X.K X.n :=
  isGeneralTypePos (dimInProof_8 searchProcedureValuationBound basisDualBasis) modelCondition_5
    arithmeticSchemeSetting_16

end Arithmetic.ProjectiveHeights
