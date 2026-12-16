module
public import P.EllipticGaloisImages.ProductFormula.NumberFieldPrimeCondition
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.PrimeMatrixCondition
public import P.EllipticGaloisImages.AuxiliaryFunctions.ModularGroupRangeFilterCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.NumberFieldPrimeCondition
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.PrimeSubgroupCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



def IsFrobeniusAtImpl {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L] (l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[K] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ l) < 1

structure KroneckerSymmetricSeparationData : Prop where
  kronecker : PrimeMvPolynomialCondition_6
  symmetricInProof_6 : ValuationPolynomialCondition
  symmetricInProof_8 : PrimeMatrixCondition_4
  symmetricInProof_7 : PrimeMatrixCondition_5
  symmetricInProof_4 : PrimePolynomialCondition
  symmetric : SubringMulActionCondition
  symmetricInProof_3 : IdealHasSumCondition
  symmetricInProof_5 : IdealEquivCondition
  separation : PrimeZModCondition_3
  linear : PrimeMatrixCondition_2
  prodEqCard : CorollariesCondition
  cardIffValuationIdentity : AnalyticOrderAtOfComplexCondition
  periodPair_7 : PeriodPairCondition
  symmetricInProof : PrimeZModCondition_2
  symmetricInProof_2 : PrimeZModCondition
  symmetricInProof_10 : PrimeZModCondition_5
  symmetricInProof_9 : PrimeZModCondition_4

end Corollaries
