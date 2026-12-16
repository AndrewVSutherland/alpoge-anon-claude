import P.EffectiveFunctionFields.BirationalPresentations.ValuationConditionMvPolynomial
import P.EffectiveFunctionFields.BirationalPresentations.Shift
import P.EffectiveFunctionFields.BirationalPresentations.BoundedDegreeLeadingCoeff
import P.EffectiveFunctionFields.BirationalPresentations.StrongInductionEqEmptyOrNonempty
import P.EffectiveFunctionFields.BirationalPresentations.HleadIsUnit
import P.EffectiveFunctionFields.BirationalPresentations.HliftLtSuccIff
import P.EffectiveFunctionFields.BirationalPresentations.MinMinLeRight
import P.EffectiveFunctionFields.BirationalPresentations.MvPolynomialAeval
import P.EffectiveFunctionFields.BirationalPresentations.HGGErase
import P.EffectiveFunctionFields.BirationalPresentations.HGGHmaps
import P.EffectiveFunctionFields.BirationalPresentations.LeadingCoeff
import P.EffectiveFunctionFields.BirationalPresentations.CardUniv
import P.EffectiveFunctionFields.BirationalPresentations.LiftCondition3
import P.EffectiveFunctionFields.BirationalPresentations.CardEquiv
import P.EffectiveFunctionFields.BirationalPresentations.KeySupportFrobenius
import P.EffectiveFunctionFields.BirationalPresentations.IdealSpan
import P.EffectiveFunctionFields.BirationalPresentations.HmonicPolynomial
import P.EffectiveFunctionFields.BirationalPresentations.RelBoundedDegree
import P.EffectiveFunctionFields.BirationalPresentations.OutPrime
import P.EffectiveFunctionFields.BirationalPresentations.LiftCondition
import P.EffectiveFunctionFields.BirationalPresentations.HCompHRoot
import P.EffectiveFunctionFields.BirationalPresentations.AddBoundSized
import P.EffectiveFunctionFields.BirationalPresentations.HkHsize
import P.EffectiveFunctionFields.BirationalPresentations.LiftCondition2
import P.EffectiveFunctionFields.BirationalPresentations.ProjChart
import P.EffectiveFunctionFields.BirationalPresentations.BGtMerge
import P.EffectiveFunctionFields.BirationalPresentations.IsNoetherianNoetherian
import P.EffectiveFunctionFields.BirationalPresentations.ArithmeticEffectiveForm
import P.EffectiveFunctionFields.BirationalPresentations.PosBoundPolynomial
import P.EffectiveFunctionFields.BirationalPresentations.AevalIdentityMvPolynomial
import P.EffectiveFunctionFields.BirationalPresentations.LeRfl
import P.EffectiveFunctionFields.BirationalPresentations.MvPolynomialCoeff
import P.EffectiveFunctionFields.BirationalPresentations.FactsWeight
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveVojtaInequality.ModelProximityRelations.BlockSizeAddLeAdd
import P.EffectiveVojtaInequality.ModelProximityRelations.HcalcCard
import P.EffectiveVojtaInequality.ModelProximityRelations.HGGAsSum
import P.EffectiveVojtaInequality.DegreeOneTransfer.IndepPowBound
import P.EffectiveVojtaInequality.ModelProximityRelations.OneBoundMax
import P.EffectiveVojtaInequality.RestrictionOfScalars.AbcStatementComputableRelativeAbc
import P.EffectiveVojtaInequality.RestrictionOfScalars.BlockSize2
import P.EffectiveVojtaInequality.DegreeOneCharPStep.BGtMvPolynomial
import P.EffectiveVojtaInequality.DegreeOneTransfer.Arithmetic
import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharP

namespace Arithmetic.CurveReduction.EffectiveFormImpl
open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm

theorem filterInProof_2 : BirationalData where
  bGt := iterateSuccPos
  house := DegreeOneTransfer.finrankFinrankPos
  hGGIndepHspanHsize := arithmeticSubmoduleMatrix
  finrankCastPos := DegreeOneTransfer.finrankCastPos DegreeOneTransfer.finrankFinrankPos DegreeOneTransfer.arithmeticInProof_57
  denominator := DegreeOneTransfer.mvPolynomialInProof_128 DegreeOneTransfer.finrankFinrankPos
  dual := arithmeticSubmoduleMatrix_15
  wide := ModelProximityRelations.hcalcCard
  specialize := ModelProximityRelations.hGGAsSum_2
  flowInProof_2 := ModelProximityRelations.indepPowBound
  merge := ModelProximityRelations.oneBoundMax
  power := boundedDegreeLeadingCoeff
  extract := strongInductionEqEmptyOrNonempty
  root := hleadIsUnit
  componentsInProof := hliftLtSuccIff
  determinant := minMinLeRight
  birationalInProof_13 := mvPolynomialAeval_27
  transfer := hGGErase
  mvPolynomialLeFinrank := hGGHmaps
  step := leadingCoeffInProof
  chartImpl := cardUniv_2
  arithmeticEffectiveForm_2 := liftCondition_181
  projection := cardEquiv_2
  components := keySupportFrobenius
  simple := idealSpan_33
  reduced := hmonicPolynomial
  rootIff := relBoundedDegree
  retraction := (factsMk arithmeticEffectiveForm_28 posBoundPolynomial aevalIdentityMvPolynomial leRfl_20 mvPolynomialCoeff_9 factsWeight)
  one := outPrime_20
  zero := liftCondition_162
  normal := hCompHRoot
  kill := addBoundSized
  algebra := hkHsize
  diagonal := liftCondition_110
  integral := projChart
  point := bGtMerge_2

theorem jumpBaseBound_4 :
    MvPolynomialCardCondition_11 (jump^[7] (baseBound E.constantZero blockSize)) :=
  jumpInProof_13 filterInProof_2 (blockSizeAddLeAdd E.constantZero blockSize constantZeroInProof blockSizeInProof).1
    (blockSizeAddLeAdd E.constantZero blockSize constantZeroInProof blockSizeInProof).2

theorem jumpBaseBound_2 :
    ValuationConditionMvPolynomial_3 (jump^[8] (baseBound E.constantZero blockSize)) :=
  jumpInProof_19 filterInProof_2 (blockSizeAddLeAdd E.constantZero blockSize constantZeroInProof blockSizeInProof).1
    (blockSizeAddLeAdd E.constantZero blockSize constantZeroInProof blockSizeInProof).2

theorem arithmeticInProof_212 :
    Arithmetic.CurveReduction.IdealMvPolynomialCondition_17 :=
  isNoetherianNoetherian_6 DegreeOneTransfer.finrankFinrankPos _ (jumpLift iterateSuccPos
    (blockSizeAddLeAdd E.constantZero blockSize constantZeroInProof blockSizeInProof).1 7 0).2.1 jumpBaseBound_4

end Arithmetic.CurveReduction.EffectiveFormImpl
