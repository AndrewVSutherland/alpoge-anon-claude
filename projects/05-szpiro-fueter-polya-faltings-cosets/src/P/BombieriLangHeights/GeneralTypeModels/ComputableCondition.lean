import P.BombieriLangHeights.GeneralTypeModels.AndEqTrueAllEqTrue
import P.BombieriLangHeights.GeneralTypeModels.GenInl
import P.BombieriLangHeights.GeneralTypeModels.DualBGt
import P.BombieriLangHeights.DivisorialModels.RelevantExistsPrimitiveElement
import P.BombieriLangHeights.GeneralTypeModels.LiftCondition
import P.BombieriLangHeights.GeneralTypeModels.FiniteTypeSubalgebra
import P.BombieriLangHeights.GeneralTypeModels.IsNoetherianRingLocalization
import P.BombieriLangHeights.GeneralTypeModels.AevalDistinctMvPolynomial
import P.BombieriLangHeights.SearchProcedures.OptionCasesOnPrimrec
import P.BombieriLangHeights.SearchProcedures.SearchProcedureValuationBound
import P.BombieriLangHeights.SearchProcedures.ComputableSucc
import P.BombieriLangHeights.GeneralTypeModels.HmonoMonotone
import P.BombieriLangHeights.GeneralTypeModels.HsmoothHcharts
import P.BombieriLangHeights.GeneralTypeModels.ElimCoeff
import P.BombieriLangHeights.GeneralTypeModels.DecodeSearchProcedure
import P.BombieriLangHeights.GeneralTypeModels.AsIdealAdjoin
import P.BombieriLangHeights.GeneralTypeModels.ArithmeticSchemeSetting
import P.BombieriLangHeights.GeneralTypeModels.OfAlgebraMapEqSubsingleton
import P.BombieriLangHeights.GeneralTypeModels.BasisDualBasis
import P.BombieriLangHeights.GeneralTypeModels.LinearEquivOfBijective
import P.BombieriLangHeights.GeneralTypeModels.SubringSumMem
import P.BombieriLangHeights.GeneralTypeModels.FunctionField
import P.BombieriLangHeights.GeneralTypeModels.IsRegularRingIsRegularRingIff
import P.BombieriLangHeights.GeneralTypeModels.HnormalLocalization
import P.BombieriLangHeights.GeneralTypeModels.IsFractionRingFiniteType
import P.BombieriLangHeights.GeneralTypeModels.SubmoduleSpan
import P.BombieriLangHeights.GeneralTypeModels.PrimeSpectrumAsIdeal
import P.EffectiveVojtaInequality.FunctionFieldDerivations.Arithmetic2
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveVojtaInequality.ModelProximityRelations.ComputableConst
import P.EffectiveVojtaInequality.FunctionFieldDerivations.LiftCondition
import P.EffectiveLogDerivatives.IteratedJumpBounds.HconstJumpBaseHG

namespace Arithmetic.V.SchemeSetting

theorem computableCondition_46 (hW : ExplicitHeights.ArithmeticCondition_14) :
    RangeFindCondition ∧ ∀ h, ComputableCondition_34 h :=
  hsmoothHcharts searchProcedureValuationBound optionCasesOnPrimrec computableSucc
    (genInl (isNoetherianRingLocalization finiteTypeSubalgebra_4)
      aevalDistinctMvPolynomial)
    (decodeSearchProcedure_2 (fIdentityEtaleChart searchProcedureValuationBound))
    andEqTrueAllEqTrue hmonoMonotone dualBGt asIdealAdjoin
    liftCondition_161 arithmeticSchemeSetting_3 Arithmetic.V.DerivationCharZeroTheory.dualCondition ofAlgebraMapEqSubsingleton
    basisDualBasis linearEquivOfBijective
    (arithmeticSchemeSetting_9 isRegularRingIsRegularRingIff hnormalLocalization
      isFractionRingFiniteType subringSumMem submoduleSpanInProof_14
      primeSpectrumAsIdeal)
    subringSumMem Arithmetic.V.EffectiveForm.iterateSuccPos Arithmetic.V.EffectiveForm.computableConst
    Arithmetic.Variants.LogDerivativeLemmas.HGIterateSuccApplyTheory.goodHGArithmeticVariants Arithmetic.V.EffectiveForm.Field.liftCondition_3 hW

theorem computableCondition_88 (hW : ExplicitHeights.ArithmeticCondition_14) : BombieriLang :=
  have h := computableCondition_46 hW
  relevantExistsPrimitiveElement _ (h.2 h.1).2.2

end Arithmetic.V.SchemeSetting
