module
public import P.GaloisPrimeEstimates.ArithmeticDegree.GaloisPrimeEstimateInputs
public import P.GaloisPrimeEstimates.WitnessUpdates.LamCondition
public import P.LogMeasureWeights.LatticeResidueCounting.NotNonemptyIffEqEmptySumEmpty
public import P.GaloisPrimeEstimates.TentProfiles.LamHceil
public import P.GaloisPrimeEstimates.TentProfiles.HCdefLeRfl
public import P.GaloisPrimeEstimates.PrimeFamilies.LamNon
public import P.GaloisPrimeEstimates.ProfileRealization.SqSqrt
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.CardBound
public import P.GaloisPrimeEstimates.TowerConstants.QuantitativeMax
public import P.GaloisPrimeEstimates.ArithmeticDegree.SizeZMod
public import P.GaloisPrimeEstimates.ArithmeticDegree.Quantitative
public import P.GaloisPrimeEstimates.WitnessContexts.LeRflMax
public import P.GaloisPrimeEstimates.ArithmeticDegree.UnfoldIsLittleOLogRpowRpowAtTop
public import P.GaloisPrimeEstimates.ArithmeticDegree.WeightedPrimeSumBoundOfTruncated
public import P.GaloisPrimeEstimates.ArithmeticDegree.AllRegularizedZetaZeroFreeOfGaloisBounds
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.CardIdealEqFinrank

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl

theorem lamQuantitativeMaxLt (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hw : AlgebraMapCondition_11 L) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → TruncatedWeightedPrimeSumBound (frobeniusWeight L) (identityFrobeniusPrimes L) δ := by
  have squarefreeCondition_2 : LamNeZeroCondition L := lamInProof_24 (notNonemptyIffEqEmptySumEmpty (L := L))
  have hStepIdentity_2 : NeZeroLogCondition L := hCdefLeRfl squarefreeCondition_2
  have hZModIdentity_10 : NeZeroMeasurableConditionCondition L := coefficientNormInProof_9 (lamNon L hStepIdentity_2)
  have hRootInProof_8 : AlgebraMapLogCondition L := quantitativeMax hStepIdentity_2 (sqSqrt L squarefreeCondition_2) squarefreeCondition_2
  intro δ hValueNonneg hδ
  exact unfoldIsLittleOLogRpowRpowAtTop (L := L) hw hZModIdentity_10 hRootInProof_8 (powBoundMax (L := L) hZModIdentity_10) (quantitativeInProof_9 (L := L) hZModIdentity_10)
    (FrobeniusPrimeWitnesses.leRflMax (L := L) hZModIdentity_10) δ hValueNonneg hδ

theorem all_regularizedZeta_zeroFree_of_primeEstimateInputs (h : GaloisPrimeEstimateInputs) : AllRegularizedZetaZeroFreeRightOfHalf :=
  all_regularizedZeta_zeroFree_of_galois_bounds fun L _ _ _ δ hValueNonneg hδ =>
    weightedPrimeSumBound_of_truncated (primeConditionPrimeDiscr L) hValueNonneg hδ.le
      (lamQuantitativeMaxLt L (arithDegree h L) δ hValueNonneg hδ)

end ZeroFreeHalfPlane.Field.QuantitativeImpl
