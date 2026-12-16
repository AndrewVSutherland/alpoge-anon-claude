module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.PrimeJInv
public import P.EllipticGaloisImages.FrobeniusAtPrimes.PrimeFinrank

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem factorialPrimeJInv (hKr : PrimeMvPolynomialCondition_6) (isOfFinAddOrderInProof_5 : ValuationPolynomialCondition)
    (coeFinsetProd_2 : PrimeMatrixCondition_4) (hLogBound_47 : PrimeMatrixCondition_5)
    (argumentInProof_22 : PrimePolynomialCondition) (withTopInProof_4 : SubringMulActionCondition) (factorialInProof_9 : IdealHasSumCondition)
    (matrixGroups : IdealEquivCondition) (iSupConstZero : PrimeZModCondition_3) (hgateInProof : PrimeMatrixCondition_2)
    (hCompInProof_9 : CorollariesCondition) (hOrdNonneg : AnalyticOrderAtOfComplexCondition) (fieldRangeInProof_3 : PeriodPairCondition) (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition)
    (evalInProof_32 : PrimeZModCondition_5) (extInProof_6 : PrimeZModCondition_4) (hEvalGtElim : NumberFieldMatrixInfinitePlaceData) (overInProof_24 : NumberFieldHeightOneSpectrum_4)
    (errInProof_16 : NumberFieldPrimeCondition_2) (hD : PrimeSubgroupCondition_2) (hTB : FInProof_2) : RealConditionCondition_4 := by
  intro hL
  have hT : KroneckerSymmetricSeparationData := ⟨hKr, isOfFinAddOrderInProof_5, coeFinsetProd_2, hLogBound_47, argumentInProof_22, withTopInProof_4, factorialInProof_9, matrixGroups, iSupConstZero, hgateInProof, hCompInProof_9, hOrdNonneg,
    fieldRangeInProof_3, withTopInProof_6, withTopInProof_5, evalInProof_32, extInProof_6⟩
  exact ⟨primeJInv hT hEvalGtElim overInProof_24 errInProof_16 hD hTB hL,
    primeFinrank hT hEvalGtElim overInProof_24 errInProof_16 hL⟩

end Corollaries
