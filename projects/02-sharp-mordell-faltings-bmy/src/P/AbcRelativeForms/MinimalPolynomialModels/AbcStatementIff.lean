import P.ArithmeticVariants.SharpInequalityAssembly.MaxQuotMonotoneConditionGradientData
import P.AbcRelativeForms.EtaleCharts.FinrankBoundPowLePowRight
import P.AbcRelativeForms.MinimalPolynomialModels.CardCardSum
import P.AbcRelativeForms.MinimalPolynomialModels.ExistsEtaleChart
import P.AbcRelativeForms.EtaleCharts.BGtHc
import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg
import P.AbcRelativeForms.MinimalPolynomialModels.PowNonnegIntegralClosure
import P.AbcRelativeForms.MinimalPolynomialModels.ArithmeticSubmoduleMatrix4
import P.AbcRelativeForms.MinimalPolynomialModels.HcoefOneLePow
import P.AbcRelativeForms.MinimalPolynomialModels.NatDegree
import P.AbcRelativeForms.MinimalPolynomialModels.AevalDerivation
import P.AbcRelativeForms.MinimalPolynomialModels.ArithmeticSubmoduleMatrix3
import P.AbcRelativeForms.MinimalPolynomialModels.MvPolynomialSmallAevalIsLeftDataMono
import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAllDegrees

namespace Arithmetic.One
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm

theorem modelInProof_12 (model : ArithmeticRelativeFormCondition) : MatrixSectionsModelGateData :=
  ⟨aEqEmpty, sumIdentityEvalIdentity, valuationIdentityArch, cardCardSum, model, bGtHc⟩

open Arithmetic.WittVectorMethod.NumberFieldSide in
theorem aevalDerivationLeRfl : ArithmeticSubmoduleMatrixCondition_2 PrimeCharPCondition.arithmeticSubmoduleMatrix_3 := fun _ _ _ _ _ _ S hd hX hdb hrel =>
  PrimeCharPCondition.leAddLeftLeAddRight powLePowRightTotalDegreeNeg finrankBoundFinrankNonneg arithmeticSubmoduleMatrix_10 hcoefOneLePow natDegreeInProof
    (arithmeticSubmoduleMatrix_28 finrankBoundFinrankNonneg (aevalDerivation arithmeticSubmoduleMatrix_10)) (fun _ => le_rfl) S hd hX hdb hrel

theorem abcStatementSharpInequalityAll_3 (step : MatrixTranslateIsSymmPhaseCases) : AbcStatement.SharpInequalityAllDegrees := fun d n F _ _ hF x h0 h1 =>
  (dualContractionCoordinateCompare aevalDerivationLeRfl WittVectorMethod.NumberFieldSide.abcStatementLtLog WittVectorMethod.NumberFieldSide.monoInProof_8
    step d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (finrankBoundPowLePowRight d n)))

theorem abcStatementIff_2 : AbcStatement.SharpInequalityAllDegrees ↔ AbcStatement.SharpInequalityAtTowerCondition := Iff.rfl

end Arithmetic.One
