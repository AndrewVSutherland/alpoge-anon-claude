import P.SpecialClosureComplexity.AdicGaloisRepresentations.FactorialBoundFactorial
import P.SpecialClosureComplexity.AdicGaloisRepresentations.FactorialBoundCut
import P.SpecialClosureComplexity.AdicGaloisRepresentations.MatrixAckMembership
import P.SpecialClosureComplexity.AdicGaloisRepresentations.BrBt
import P.SpecialClosureComplexity.AdicGaloisRepresentations.FixedFieldMemIcc
import P.SpecialClosureComplexity.Eigenspaces.SubmoduleCastPos
import P.SpecialClosureComplexity.AdicGaloisRepresentations.EvalBallCondition
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ValuationBound
import P.SpecialClosureComplexity.AdicGaloisRepresentations.IntermediateFieldFixedField
import P.SpecialClosureComplexity.AdicGaloisRepresentations.FullCondition4
import P.SpecialClosureComplexity.AdicGaloisRepresentations.OneIdentity
import P.SpecialClosureComplexity.AdicGaloisRepresentations.SubmoduleBound
import P.SpecialClosureComplexity.AdicGaloisRepresentations.FullCondition2
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ValuationSubring
import P.SpecialClosureComplexity.AdicGaloisRepresentations.MatrixCard
import P.SpecialClosureComplexity.AdicGaloisRepresentations.FullCondition3
import P.SpecialClosureComplexity.AdicGaloisRepresentations.MatrixLim
import P.SpecialClosureComplexity.AdicGaloisRepresentations.PowMemIdeal
import P.SpecialClosureComplexity.AdicGaloisRepresentations.LogBound
import P.SpecialClosureComplexity.AdicGaloisRepresentations.SeparableCommute
import P.SpecialClosureComplexity.AdicGaloisRepresentations.FullConditionCondition
import P.SpecialClosureComplexity.AdicGaloisRepresentations.LeAntisymmFinrankBound
import P.SpecialClosureComplexity.AdicGaloisRepresentations.OneLtLog
import P.SpecialClosureComplexity.AdicGaloisRepresentations.SubgroupMemPts
import P.SpecialClosureComplexity.AdicGaloisRepresentations.AddBound
import P.SpecialClosureComplexity.AdicGaloisRepresentations.CorootWeight
import P.SpecialClosureComplexity.AdicGaloisRepresentations.MapInv
import P.SpecialClosureComplexity.Eigenspaces.ExtOfMulVecSingleSumMulVec
import P.SpecialClosureComplexity.AdicGaloisRepresentations.FiniteSpectrumCommuteOfMemAdjoinSingletonOfCommute
import P.SpecialClosureComplexity.AdicGaloisRepresentations.CenterInvariant
import P.SpecialClosureComplexity.Eigenspaces.AdjoinLeSubmodule
import P.SpecialClosureComplexity.Eigenspaces.NilRankToZMod
import P.SpecialClosureComplexity.HilbertFunctionBounds.AddBoundContinuous
import P.SpecialClosureComplexity.AdicGaloisRepresentations.Submonoid
import P.SpecialClosureComplexity.AdicGaloisRepresentations.IntegralBasisEncardProd
import P.SpecialClosureComplexity.AdicGaloisRepresentations.DifferentiableAtEqEval

set_option autoImplicit false
namespace PureShimura.SpecialClosureComplexity.ForAllDataInProof
open GaloisRepresentations
theorem absoluteValueEqNorm (_ : F.CanonicalHeightsImpl) (_ : F.LieSubmoduleCondition) (_ : F.LieValuationPrimesCondition) (_ : F.SymplecticGroupSubDepCondition) (_ : SubmoduleIsHomogeneousCondition) (_ : LieDerivationCondition) (_ : AdelicGaloisAction.MatrixCondition_3) (p : ToMonoidHomUnderTheory.ValuationSubringComapCondition) (d : SiegelModularVarieties.GaloisOrbitLemmas.IntermediateFieldIsAlgClosed) (r : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition)
    {S : EvenAevalIdentityValuationData} (x : Ext S) (_ : SubalgebraPrimeCondition_2 S) (_ : AevalIdentitySubmoduleSubmodule) : R1Impl S ∧ MatrixSubmoduleCondition_7 S := by
  have := x.ar.2.2.1
  have := fullCondition_4; have := B.oneIdentity_20; have := B.submoduleBound_3; have := fullCondition_2; have := fullCondition_3; have := fullCondition_5; have := matrixLim
  have := mulIdentityLieIdeal; have := leAntisymmFinrankBound; have := finInProof_11; have := A.measureMa; have := A.submodulePderivGt; have := A.degreeEqPow; have := A.finrankStrongInductionOn; have := B1Impl.impCoprimeFactorialOfLt
  have := B1Impl.valuationSubringInjective; have := expAevalIdentity.mvPolynomialXCharpoly; have := expAevalIdentity.addBoundContinuous; have := haveICharZeroOfInjectiveAlgebraMap; have := AdicIndexBounds.expAevalIdentity.polynomialIdentityLog; have := AdicIndexBounds.expAevalIdentity.valuationBound_5; have := E.algebraMapIdentity_4; have := logBound_230
  have c : E.EqvSymCondition → SubmoduleFiniteDimensionalCondition := fun c => powBoundNumberField c p d r
  have : E.EqvSymCondition → RangeFilterFiniteDimensional := fun h => subgroupInProof.haveIIntermediateField finInProof_11 (c h) fullCondition_4 B.oneIdentity_20
  have : PrimeMatrixCondition_6 := by apply ringHomMapMatrix <;> with_reducible assumption
  have : ValuationConditionLieCondition := by apply CardConditionSubmonoidEndCondition <;> with_reducible assumption
  have : SubfieldSubringCondition := by apply SubringContainsSpecialLinear_7 <;> with_reducible assumption
  have : MatrixIsIntegralCondition := by apply B1Impl.powMemIdeal <;> with_reducible assumption
  have : subalgebraExpSym := by apply MulVecSingleOneCastInjectiveTheory.aevalIdentity_46 <;> with_reducible assumption
  have : GaloisRepresentations.MvPolynomialSubgroupCondition := by apply B1Impl.oneLtLog <;> with_reducible assumption
  have : ValuationPrimesAevalIdentity_2 := by apply B1Impl.sepMatrix <;> with_reducible assumption
  have : ValuationPrimesAevalIdentity := by apply B1Impl.replaceMatrix <;> with_reducible assumption
  have : MatrixContainsSpecialLinearCondition := by apply B1Impl.continuousLinearMapProj <;> with_reducible assumption
  have : RangeFilterMatrixCondition := by apply subgroupInProof_6.impHa <;> with_reducible assumption
  have : DetDiagonalFMembershipCondition := by apply MonoCondition.submoduleCastPos <;> with_reducible assumption
  have : Ext S → SubmoduleSubalgebraCondition_5 S := by apply B.topFactorialBound <;> with_reducible assumption
  have : ExtArtinLSeriesCondition S := by apply B.polynomialIdentityLog <;> with_reducible assumption
  have : ExtArtinLSeriesCondition_2 S := by apply B.factorialBoundFactorial_2 <;> with_reducible assumption
  have : CasesZeroCondition S := by apply MvPowerSeriesMonomialCondition.factorialBoundCut <;> with_reducible assumption
  have : IsProbabilityMeasureCondition S := by apply MonoCondition.fixedFieldMemIcc <;> with_reducible assumption
  have : ArtinLSeriesCondition_6 S := by apply subgroupInProof_6.uniformBoundsArtinLSeries <;> with_reducible assumption
  have : ArtinLSeriesCondition_8 S := by apply subgroupInProof_6.valuationBound_5 <;> with_reducible assumption
  have : ArtinLSeriesCondition_10 S := by apply MvPowerSeriesMonomialCondition.matrixAckMembership <;> with_reducible assumption
  have : GaloisRepresentations.CoefficientNormFamCondition_2 S := by apply MvPowerSeriesMonomialCondition.residueIffSub <;> with_reducible assumption
  have : GaloisRepresentations.ExtSubalgebraCondition_3 S := by apply MvPowerSeriesMonomialCondition.absoluteValueEqNorm <;> with_reducible assumption
  apply algebraicIndependentAlgebraic S <;> with_reducible assumption
end PureShimura.SpecialClosureComplexity.ForAllDataInProof
