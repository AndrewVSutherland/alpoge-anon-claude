import P.SiegelModularVarieties.EtaleCoordinates.SymHC
import P.SiegelModularVarieties.EtaleCoordinates.MaxIdentityPairIdentity
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleMatrix3
import P.SiegelModularVarieties.SiegelSpaceAction.ArithmeticAction
import P.SiegelModularVarieties.EtaleCoordinates.MemBallSelfToFun
import P.SiegelModularVarieties.EtaleCoordinates.SubmodulePushNeg
import P.SiegelModularVarieties.EtaleCoordinates.LieSubalgebraIff
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleSpanInduction
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleExistsIsCompl
import P.SiegelModularVarieties.EtaleCoordinates.ToFunOfReal
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleSubSelf
import P.SiegelModularVarieties.SiegelSpaceAction.DenSym
import P.SiegelModularVarieties.SiegelSpaceAction.PolynomialDerivative
import P.SiegelModularVarieties.SiegelSpaceAction.MvPolynomialEval
import P.SiegelModularVarieties.SiegelSpaceAction.ElimFiniteSubcoverMemI
import P.SiegelModularVarieties.SiegelSpaceAction.ConnectedComponentInSubsetMem
import P.SiegelModularVarieties.SiegelSpaceAction.IdealConditionMatrix
import P.SiegelModularVarieties.SiegelSpaceAction.ToFunBlockDiagonal
import P.SiegelModularVarieties.SiegelSpaceAction.MulIdentityOfReal
import P.SiegelModularVarieties.SiegelSpaceAction.SymOfApply
import P.SiegelModularVarieties.SiegelSpaceAction.ArithmeticActionSym
import P.SiegelModularVarieties.SiegelSpaceAction.SymPosDef
import P.SiegelModularVarieties.SiegelSpaceAction.IdealConditionHopen
import P.SiegelModularVarieties.SiegelSpaceAction.Subgroup
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionHopen
import P.SiegelModularVarieties.EtaleCoordinates.HSAnalyticAt
import P.SiegelModularVarieties.EtaleCoordinates.MvPolynomialEval2
import P.SiegelModularVarieties.EtaleCoordinates.MvPolynomialEval
import P.SiegelModularVarieties.EtaleCoordinates.HpSubmodule
import P.SiegelModularVarieties.EtaleCoordinates.EqEmptyOrNonemptyLoc
import P.SiegelModularVarieties.SiegelSpaceAction.HsurjHball
import P.SiegelModularVarieties.EtaleCoordinates.EvalSpanBound
import P.SiegelModularVarieties.EtaleCoordinates.HcardCard
import P.SiegelModularVarieties.EtaleCoordinates.LieAlgebraSymplectic
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ExpSummable
import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymGtSymDistinct
import P.SiegelModularVarieties.EtaleCoordinates.InrSummable
import P.SiegelModularVarieties.EtaleCoordinates.ContinuousOnUnivContinuousOn
import P.SiegelModularVarieties.EtaleCoordinates.CarrierMulMem
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionGam
import P.SiegelModularVarieties.EtaleCoordinates.InrIntermediateField
import P.SiegelModularVarieties.EtaleCoordinates.OverSpecHv
import P.SiegelModularVarieties.EtaleCoordinates.HrestInrSubmodule
import P.SiegelModularVarieties.EtaleCoordinates.SpanUnivDen
import P.SiegelModularVarieties.EtaleCoordinates.HstabCard
import P.SiegelModularVarieties.EtaleCoordinates.LocHcard
import P.SiegelModularVarieties.EtaleCoordinates.SubmoduleSpanBound
import P.SiegelModularVarieties.PureShimuraAssembly.All
import P.SiegelModularVarieties.ThetaCharacteristicMaps.DvdTransHL
import P.SiegelModularVarieties.PureShimuraAssembly.SubgroupSubDep
import P.SiegelModularVarieties.ThetaCharacteristicMaps.SizeGtPosOfNeZero
import P.SiegelModularVarieties.ProductLieSubalgebras.SubmatrixMulKroneckerMul
import P.SiegelModularVarieties.PureShimuraAssembly.HpMkQ
import P.SiegelModularVarieties.ThetaCharacteristicMaps.PolynomialAlgebraLemmas
import P.SiegelModularVarieties.ThetaValueFields.MvPolynomial
import P.SiegelModularVarieties.PureShimuraAssembly.OrbitOver
import P.SiegelModularVarieties.PureShimuraAssembly.MapDomainEqDegree
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.HaveIAlgebraMap
import P.SiegelModularVarieties.AnalyticDiscs.RowCoordinates
import P.SiegelModularVarieties.AnalyticDiscs.ISqEval
import P.SiegelModularVarieties.PureShimuraAssembly.TotalDegreeEqAeval
import P.SiegelModularVarieties.PureShimuraAssembly.MvPolynomialIffValuation
import P.SiegelModularVarieties.PureShimuraAssembly.Split
import P.SiegelModularVarieties.ThetaValueFields.AdjoinMembership
import P.SiegelThetaBounds.ThetaNullValues.HeightLeFinrank
import P.SiegelModularVarieties.PureShimuraAssembly.AffineHeightLeAdd
import P.SiegelModularVarieties.AnalyticDiscs.EquivPerm
import P.SiegelModularVarieties.AnalyticDiscs.StarRingEndSqNorm
import P.SiegelModularVarieties.AnalyticDiscs.StarRingEndAnalyticOnNhdId
import P.SiegelModularVarieties.AnalyticDiscs.HHolHcLe
import P.SiegelModularVarieties.AnalyticDiscs.MatrixEqArithmeticAction
import P.SiegelModularVarieties.PureShimuraAssembly.DiagonalEqZero
import P.SiegelModularVarieties.ThetaValueFields.SymNatCastMem
import P.SiegelModularVarieties.ThetaValueFields.MvPolynomialIffHyperfilter
import P.SiegelModularVarieties.PureShimuraAssembly.Submodule
import P.SiegelModularVarieties.PureShimuraAssembly.BallDenseIInterOfIsOpen
import P.SiegelModularVarieties.PureShimuraAssembly.HballMetric
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DsimpElim
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.HselfUnfoldHtrans
import P.SiegelSubdomainBounds.SiegelReductionTheory.HNHselfUnfold
import P.SiegelSubdomainBounds.SiegelReductionTheory.HselfUnfoldHcont
import P.SiegelSubdomainBounds.SiegelReductionTheory.CountableCondition
import P.SiegelModularVarieties.SiegelComplexStructures.DvdRflAlg
import P.SiegelModularVarieties.EtaleCoordinates.ValuationBoundEvalIff
import P.SiegelModularVarieties.PureShimuraAssembly.CoeffConstantZeroCondition
import P.SiegelModularVarieties.SiegelComplexStructures.SubmoduleMatrix
import P.SiegelModularVarieties.SiegelComplexStructures.CoefficientNorm
import P.SiegelModularVarieties.SiegelComplexStructures.StrongInductionOnEvenOrOdd
import P.SiegelModularVarieties.PureShimuraAssembly.IntermediateFieldAdjoin
import P.SiegelModularVarieties.SiegelComplexStructures.SubmoduleMatrix2
import P.SiegelModularVarieties.SiegelComplexStructures.CardFactorialMap
import P.SiegelModularVarieties.SiegelComplexStructures.CountableConditionPowerSeries
import P.SiegelModularVarieties.PureShimuraAssembly.ElimHGdefMap
import P.SiegelModularVarieties.PureShimuraAssembly.EmbBall
import P.SiegelModularVarieties.SiegelComplexStructures.SummableExp
import P.SiegelModularVarieties.NoetherianClosedSets.OfFun
import P.SiegelModularVarieties.NoetherianClosedSets.Subgroup
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrix2
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrix5
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrix4
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrixBinaryPolynomial
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrixBinaryPolynomial2
import P.SiegelModularVarieties.NoetherianClosedSets.SubgroupBinaryPolynomial
import P.SiegelModularVarieties.NoetherianClosedSets.SubIff
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrixBinaryPolynomial3
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrix3
import P.SiegelModularVarieties.NoetherianClosedSets.TermSubfieldInProof
import P.SiegelModularVarieties.NoetherianClosedSets.SubmoduleMatrixSubgroup
import P.SiegelModularVarieties.NoetherianClosedSets.WMembershipLeAntisymm
import P.SiegelModularVarieties.SiegelComplexStructures.Bound
import P.SiegelModularVarieties.AnalyticDiscs.HqMem
import P.SiegelModularVarieties.PureShimuraAssembly.Hscalar
import P.SiegelModularVarieties.PureShimuraAssembly.ValuationConditionInlCondition
import P.SiegelModularVarieties.PureShimuraAssembly.IntermediateField
import P.SiegelModularVarieties.PureShimuraAssembly.LogHeightSmulEqLogHeightOfModuleFinite
import P.MumfordTateHeights.ThetaFunctions.ExtendScalarsMemNonunitsIffOr
import P.MumfordTateHeights.ThetaValueBounds.SubalgebraCoreCondition
import P.SiegelModularVarieties.PureShimuraAssembly.PowEqRange
import P.SiegelModularVarieties.PureShimuraAssembly.SpanBoundLeK
import P.SiegelModularVarieties.PureShimuraAssembly.AddBoundSubring
import P.SiegelModularVarieties.PureShimuraAssembly.RowIdentity
import P.SiegelModularVarieties.BoundedRealizations.FillMetric
import P.PureShimuraVarieties.GaloisActionOnPoints.AppendGt
import P.SpecialClosureComplexity.AdicGaloisRepresentations.FullCondition
import P.SpecialClosureComplexity.Eigenspaces.OutPrime
import P.SpecialClosureComplexity.AuxiliaryModularForms.WithReducibleLie
import P.SiegelModularVarieties.PureShimuraAssembly.MulVecLinLeAntisymm
import P.SiegelModularVarieties.PureShimuraAssembly.VanishingIdealIff
import P.SiegelModularVarieties.PureShimuraAssembly.OfNatCond
import P.SiegelModularVarieties.PureShimuraAssembly.SubgroupZMod
import P.IntegralShimuraModels.AutomorphicGradedModel.TraceDivisibilityY
import P.SiegelModularVarieties.PureShimuraAssembly.ExistsDetNatAbs
import P.MixedShimuraVarieties.JacobiForms.Pull
import P.MixedShimuraVarieties.MixedCaseAssembly.BIsHomogeneousX
import P.MixedShimuraVarieties.MixedCaseAssembly.DerivInd
import P.PureShimuraVarieties.GeneralPosition.AevalEqZero
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.SubmoduleMatrixSubalgebra
import P.SiegelThetaBounds.MonodromyBounds.FourAddMonoidHom
import P.SiegelThetaBounds.MonodromyBounds.GenIdentity
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.AevalEqSpan2
import P.SiegelModularVarieties.PureShimuraAssembly.MemSInfOneHalfLtOne
import P.SiegelModularVarieties.PureShimuraAssembly.ProdEqOne
import P.PureShimuraVarieties.HermitianSymmetricDomains.AevalIff
import P.PureShimuraVarieties.HermitianSymmetricDomains.AlgebraicNumbers
import P.SiegelModularVarieties.ThetaValueFields.IsIntegralDistinct2
import P.SiegelModularVarieties.ThetaValueFields.Shift
import P.SiegelModularVarieties.ThetaValueFields.EvalEqFderiv
import P.SiegelModularVarieties.ThetaValueFields.ValuationSubring2
import P.SiegelModularVarieties.ThetaValueFields.MvPolynomialEqAeval
import P.SiegelThetaBounds.MonodromyBounds.FderivLeNonnegative2
import P.SiegelModularVarieties.PureShimuraAssembly.HconnSubgroupSubalgebra
import P.SiegelThetaBounds.IntegralClosureBounds.MonomialEqPow
import P.SiegelThetaBounds.ThetaMapImages.MvPolynomialCardCondition
import P.SiegelThetaBounds.WronskianDivisibility.OptionEquivLeftPderiv
import P.SiegelModularVarieties.PureShimuraAssembly.MulEqDiagonal
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType4
import P.PureShimuraVarieties.HermitianSymmetricDomains.MinpolySeparable
import P.SiegelModularVarieties.PureShimuraAssembly.SubringTotalDegree
import P.SiegelModularVarieties.PureShimuraAssembly.EvalEqDerivative
import P.SiegelModularVarieties.PureShimuraAssembly.MinpolyIdentityCoeff
import P.SiegelModularVarieties.PureShimuraAssembly.CcForallMemMap
import P.SiegelModularVarieties.PureShimuraAssembly.Matrix
import P.SiegelModularVarieties.PureShimuraAssembly.MatrixIdentity
import P.SiegelModularVarieties.PureShimuraAssembly.OneLeTwoAut
import P.SiegelThetaBounds.ThetaMapImages.SpanBound
import P.SiegelModularVarieties.PureShimuraAssembly.HcomapRange
import P.SiegelThetaBounds.ThetaMapImages.Chart
import P.PureShimuraVarieties.AdelicGaloisAction.EnvAut
import P.IntegralShimuraModels.AutomorphicGradedModel.GivenLeafTheoryLemmas
import P.PureShimuraBounds.EffectiveWitnesses.Submodule
import P.PureShimuraVarieties.LieLattices.SubMemSubmodule
import P.SiegelModularVarieties.PureShimuraAssembly.SumsTailGt
import P.PureShimuraVarieties.RootsAndWeights.MoveGen
import P.PadicFrobeniusMethod.WeightSupportedMatrices.ElimZeroCondition
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PadicNormPLtOne
import P.PadicFrobeniusMethod.WeightSupportedMatrices.GrpRat
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.TendstoGtCoeff
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.ConstantCoeffEqAlgebraMap
import P.PadicFrobeniusMethod.WeightSupportedMatrices.Valuation
import P.PadicFrobeniusMethod.WeightSupportedMatrices.LeRflUnit
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SelNat2
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SelDen
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.CoprimeMulRightRightDivisibleHull
import P.PureShimuraVarieties.AdelicGaloisAction.AddBoundFactorialBound
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.MonotoneFilterRightTwo
import P.PadicFrobeniusMethod.FrobeniusDeformations.ExceptionalSubringMap
import P.PadicFrobeniusMethod.WeightSupportedMatrices.PowerSeriesFull
import P.PadicFrobeniusMethod.WeightSupportedMatrices.ConstantCoeffMulEqOneComm
import P.SiegelModularVarieties.PureShimuraAssembly.IsNilpotentMulOneAdd
import P.SiegelModularVarieties.PureShimuraAssembly.ToFunInvFun
import P.SiegelModularVarieties.PureShimuraAssembly.ToRingHomSubfield
import P.SiegelModularVarieties.PureShimuraAssembly.PadicAlgClIha
import P.PadicFrobeniusMethod.TorusFrobeniusComparison.Subgroup
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.RedSelGrp
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.ValuationIff
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.PrimrecPrimrecRelConditionMap
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ValInvEqInvValMemSetOf
import P.PadicFrobeniusMethod.EffectiveSizeLevels.UnitsToSubmonoid
import P.PadicFrobeniusMethod.WeightSupportedMatrices.IntegralIdentityIdentity
import P.PadicFrobeniusMethod.WeightSupportedMatrices.ToSubringF
import P.PadicFrobeniusMethod.EffectiveInputBounds.MatrixIdentityEqToP
import P.PadicFrobeniusMethod.EffectiveSizeLevels.OfNeZeroPowDvdPow
import P.PadicFrobeniusMethod.FrobeniusDeformations.TendstoGtCompletion
import P.PadicFrobeniusMethod.EffectiveSizeLevels.StarIdentity
import P.PadicFrobeniusMethod.EffectiveSizeLevels.NormIdentity
import P.PadicFrobeniusMethod.EffectiveSizeLevels.DvdSubLeftDvdMulLeft
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.DiagonalPowDiagonalApplyEq
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPolynomialMonomial
import P.SiegelModularVarieties.PureShimuraAssembly.MulVecDiagonalMultiset
import P.PadicFrobeniusMethod.WeightSupportedMatrices.AffineHeight
import P.SiegelModularVarieties.PureShimuraAssembly.MvPowerSeriesDegree
import P.SiegelModularVarieties.PureShimuraAssembly.NegEqZeroConstantCoeff
import P.PadicFrobeniusMethod.FormalEtaleness.OneLtValuation
import P.PadicFrobeniusMethod.EffectiveSizeLevels.ValuationIdentity
import P.PadicFrobeniusMethod.WeightSupportedMatrices.AlgebIdentityAbsLe
import P.SpecialClosureComplexity.HilbertFunctionBounds.AddGtAevalIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.EqOfLeOfFinrankLeImpLeft
import P.PureShimuraBounds.PolydiscPointCounting.ResidualByPow
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.FiniteLengthLeLead
import P.PadicFrobeniusMethod.EffectiveInputBounds.PowerSeriesToLoc
import P.PadicFrobeniusMethod.WeightSupportedMatrices.Submodule
import P.PureShimuraVarieties.AdelicGaloisAction.HuExpSym
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.TraceEqSum
import P.PureShimuraVarieties.AdelicGaloisAction.AlgebIdentity
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.UnitsMapCardUnitsEqTotient
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.Types
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowIdentityFactorial
import P.PadicFrobeniusMethod.EffectiveSizeLevels.IntermediateFieldAdjoin2
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.Subalgebra2
import P.PadicFrobeniusMethod.EffectiveSizeLevels.PrimesGam
import P.SiegelModularVarieties.PureShimuraAssembly.HaveIIsEmpty
import P.PadicFrobeniusMethod.EtaleChartHenselLifting.Top
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.LogBound
import P.PureShimuraVarieties.LieLattices.MatrixLinearCombinationApplySingle
import P.PureShimuraVarieties.RootsAndWeights.RedXIdentity
import P.PureShimuraVarieties.RootsAndWeights.MulEqPow
import P.IntegralShimuraModels.MaximalSpecialFiniteness.HasDerivAtEqEta2
import P.SiegelModularVarieties.PureShimuraAssembly.Count
import P.PureShimuraVarieties.LieLattices.MulVecNegCastInjective
import P.SiegelModularVarieties.PureShimuraAssembly.HsRange
import P.SiegelModularVarieties.PureShimuraAssembly.SmulRightAddRight
import P.PureShimuraVarieties.SymplecticEmbeddings.DynOrd
import P.IntegralShimuraModels.MaximalSpecialFiniteness.RootSetMemRootSet
import P.PureShimuraVarieties.AdelicGaloisAction.Subgroup2
import P.MumfordTateHeights.SymplecticBlockEmbeddings.LeSupOfLeSupLeIff
import P.InvariantKernelsAndNorms.RootOfUnityAverages.IncludeProj
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.SmulMonoRightIdealOfVars
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ExLeTrans
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.BijSummable
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.IsUnitDetOfRightInversePi
import P.InvariantKernelsAndNorms.WeightFiltrations.MvPolynomialCondInr
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.SingleMembershipMulIdentity
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.LinearIndependentEqInl
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AddBoundMvPolynomial
import P.InvariantKernelsAndNorms.FixedLocusForms.RedDvdMulLeft
import P.InvariantKernelsAndNorms.FixedLocusForms.Submodule
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MulNonsingInvCancelLeftDetSmul
import P.InvariantKernelsAndNorms.FixedLocusForms.AdjugateCast
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ValuationBound
import P.InvariantKernelsAndNorms.FixedLocusForms.FiniteDimensionalRankLtAleph0Iff
import P.InvariantKernelsAndNorms.FixedLocusForms.MatrixCarrier
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.NonsingInvUnitCondition
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.SubsingletonElim
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.CardHaveI
import P.InvariantKernelsAndNorms.FixedLocusForms.CircleMap
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FactorialHspan2
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.Matrix
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.Chart
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.FoundationsLemmas
import P.InvariantKernelsAndNorms.RootOfUnityAverages.Subalgebra
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MvPolynomialEqT
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.UniformPoints2
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MulEqPow
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.CodCommute
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CutPair
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.DvdOfMulRightDvdDvdOfMulLeftDvdMap
import P.PureShimuraVarieties.SiegelSets.ContinuousOnCondition
import P.SiegelModularVarieties.PureShimuraAssembly.Quotient
import P.SiegelModularVarieties.PureShimuraAssembly.MulOneMapOne
import P.PureShimuraVarieties.HermitianSymmetricDomains.BijDetComp
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.BallHasDerivAt
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.PosFintypeCardLeFinrank
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.LeAddOfNonnegLeftWr
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ToMeasurablePiFinSuccAbove
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.Eqv
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.Polynomial
import P.SiegelModularVarieties.PureShimuraAssembly.EqSelfIffTrue
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.EvalSingle
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.Tower
import P.PureShimuraVarieties.SymplecticEmbeddings.InlGtInr
import P.SiegelSubdomainBounds.SiegelReductionTheory.PNoncommRing
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.Chart
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.TransitionMap2
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ContDiffAt
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.Tower
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.SpectrumCMul
import P.SiegelModularVarieties.PureShimuraAssembly.Inj
import P.SiegelModularVarieties.AnalyticZeroLoci.Low

set_option autoImplicit false
namespace PureShimuraProof

structure AllData : Prop where
  topInProof_47 : DedekindZetaIsArithFrobAtTheory_2.NumberFieldDifferentiableOnCondition
  topInProof_42 : DedekindZetaIsArithFrobAtTheory_2.EqvSymCondition

theorem allDataHcomapRange (_o : AllData) : SiegelModularVarieties.F.SubfieldCountableCondition :=
  SiegelModularVarieties.F.cardinalInProof
theorem powerSeriesCoefficientNorm (_o : AllData) : SiegelModularVarieties.F.SubfieldCountableCondition_2 :=
  PureShimura.PadicEtaleCharts.SplitTorusWeights.arrIdentity
theorem submoduleMatrix_29 (_o : AllData) : SiegelModularVarieties.F.submoduleMatrix :=
  SiegelModularVarieties.F.submoduleMatrix_43
theorem submoduleMatrix_44 (_o : AllData) : SiegelModularVarieties.F.IsDomainFiniteTypeCondition :=
  SiegelModularVarieties.F.finiteTypeOut
theorem submoduleMatrix_34 (o : AllData) : SiegelModularVarieties.F.submoduleMatrix_9 :=
  SiegelModularVarieties.F.submoduleMatrix_31 (submoduleMatrix_44 o)
theorem submoduleMatrixHselfUnfold_2 (_o : AllData) : SiegelModularVarieties.F.ModelClosedConditionCondition_2 :=
  SiegelModularVarieties.F.ofFunInProof
theorem submoduleMatrixHselfUnfold (o : AllData) : SiegelModularVarieties.F.ModelClosedConditionCondition :=
  SiegelModularVarieties.F.submoduleMatrix_49 (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o)
theorem subgroupInProof_33 (_o : AllData) : SiegelModularVarieties.F.subgroupInProof_7 :=
  SiegelModularVarieties.F.subgroupInProof_47
theorem submoduleMatrixCoefficientNorm (_o : AllData) : SiegelModularVarieties.F.colIdentityMemValuationSubring :=
  SiegelModularVarieties.F.isInvertible
theorem binaryPolynomialSubmoduleMatrix (o : AllData) : SiegelModularVarieties.F.IdealMvPolynomialCondition_11 :=
  SiegelModularVarieties.F.isNoetherianNoetherianMap (allDataHcomapRange o)
theorem binaryPolynomial_2 (o : AllData) : SiegelModularVarieties.F.BinaryPolynomialImpl :=
  SiegelModularVarieties.F.submoduleMatrixBinaryPolynomial_3 (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (submoduleMatrixCoefficientNorm o) (binaryPolynomialSubmoduleMatrix o)
theorem submoduleMatrixCoefficientNorm_3 (_o : AllData) : SiegelModularVarieties.F.FlipClosedCondition :=
  SiegelModularVarieties.F.wMembershipLeAntisymm
theorem subIff_13 (o : AllData) : SiegelModularVarieties.F.subIff :=
  SiegelModularVarieties.F.submoduleMatrixBinaryPolynomial (submoduleMatrix_29 o) (submoduleMatrixCoefficientNorm_3 o) (submoduleMatrixHselfUnfold o) (subgroupInProof_33 o) (binaryPolynomial_2 o)
theorem submoduleMatrixSubgroup_3 (o : AllData) : SiegelModularVarieties.F.MvPolynomialSubfieldCondition :=
  SiegelModularVarieties.F.hboundRangeMap (submoduleMatrix_44 o)
theorem subgroupBinaryPolynomial (o : AllData) : SiegelModularVarieties.F.ModelSpecCondition :=
  SiegelModularVarieties.F.subgroupBinaryPolynomial_2 (submoduleMatrixSubgroup_3 o) (submoduleMatrixHselfUnfold_2 o) (subgroupInProof_33 o) (submoduleMatrixCoefficientNorm o) (binaryPolynomial_2 o) (subIff_13 o)
theorem subIffSubmoduleMatrix (o : AllData) : SiegelModularVarieties.F.ModelSpecCondition_2 :=
  SiegelModularVarieties.F.subIff_24 (powerSeriesCoefficientNorm o) (subIff_13 o)
theorem submoduleMatrixBinaryPolynomial_2 (o : AllData) : SiegelModularVarieties.F.AlgebraicNumbersSubgroupCondition :=
  SiegelModularVarieties.F.submoduleMatrixBinaryPolynomial_4 (submoduleMatrix_29 o) (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (binaryPolynomial_2 o) (subIff_13 o)
theorem submoduleMatrixSubgroup_2 (o : AllData) : SiegelModularVarieties.F.ModelSpecCondition_4 :=
  SiegelModularVarieties.F.submoduleMatrixSubgroup (allDataHcomapRange o) (powerSeriesCoefficientNorm o) (submoduleMatrix_29 o) (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (subgroupInProof_33 o) (binaryPolynomial_2 o) (subIff_13 o) (subgroupBinaryPolynomial o) (subIffSubmoduleMatrix o) (submoduleMatrixBinaryPolynomial_2 o)
theorem subgroupZMod_65 (_o : AllData) : PureShimura.AdelicGaloisAction.SubgroupCanonicalHeightsCondition :=
  PureShimura.AdelicGaloisAction.CountGeneralPositionCondition.infinitePlaceInProof_6
theorem canonicalHeights_7 (_o : AllData) : PureShimura.F.CanonicalHeightsImpl :=
  PureShimura.L.canonicalHeights
theorem lieInProof_11 (_o : AllData) : PureShimura.Lie.PtsBijOnCondition :=
  PureShimura.L.lieInProof_3
theorem lieInProof_10 (_o : AllData) : PureShimura.Lie.TailGtPolynomialCondition :=
  PureShimura.L.lieInProof_6
theorem lieLieTheor (_o : AllData) : PureShimura.F.LieSubmoduleCondition :=
  PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition.addBound_3
theorem lieHcMin_2 (o : AllData) : PureShimura.F.LieSubmoduleSubmoduleCondition_3 :=
  PureShimura.L.subAddCancelAddMem (lieInProof_11 o) (lieInProof_10 o) (lieLieTheor o)
theorem lieHcMin (_o : AllData) : PureShimura.F.SymplecticGroupSubDepCondition :=
  PureShimura.L.injMatrix
theorem lieHcMin_3 (_o : AllData) : PureShimura.F.LieClosureCondition :=
  PureShimura.InvariantKernel.onePoint_31.lieClosure
theorem hcMinCoefficientNorm (_o : AllData) : SiegelModularVarieties.NumberFieldFinrankCondition_7 :=
  SiegelModularVarieties.hcMin
theorem findLie (o : AllData) : PureShimura.LieDerivationCondition :=
  PureShimura.R.mulBoundCardGt (hcMinCoefficientNorm o)
theorem findFindLie (o : AllData) : PureShimura.F.RelBoundSubmoduleSubmoduleCondition_2 :=
  PureShimura.TorCondition.find (findLie o)
theorem lieTheor (_o : AllData) : PureShimura.N.EqvSymCondition :=
  PureShimura.L.continuousContinuous
theorem lieLieTheor_2 (o : AllData) : PureShimura.F.LieSubmoduleSubmoduleCondition :=
  PureShimura.L.antisymmPowBound (lieInProof_11 o) (lieInProof_10 o) (lieTheor o)
theorem schemeSettingSubmoduleMatrix (_o : AllData) : SiegelModularVarieties.SubmoduleMatrixSpanBoundCondition :=
  SiegelModularVarieties.SchemeSettingImpl.subgroupSubDep
theorem submoduleMatrixIdealCondition_4 (_o : AllData) : SiegelModularVarieties.IsOpenDifferentiableOnCondition_3 :=
  SiegelModularVarieties.withTopZeroAdd
theorem submoduleMatrixIdealCondition (o : AllData) : SiegelModularVarieties.IdealMvPolynomialCondition_4 :=
  schemeSettingSubmoduleMatrix o (submoduleMatrixIdealCondition_4 o)
theorem submoduleMatrix_59 (_o : AllData) : SiegelModularVarieties.DifferentiableOnMetricCondition :=
  SiegelModularVarieties.hballMetric
theorem mvPolynomialInProof_277 (_o : AllData) : PureShimura.mvPolynomialInProof_2.ThmCondition :=
  PureShimura.mvPolynomialInProof_2.subringInProof_26
theorem mvPolynomialInProof_281 (_o : AllData) : PureShimura.mvPolynomialInProof_2.LieContinuousOnCondition :=
  PureShimura.mvPolynomialInProof_2.existsIdealSpan
theorem mvPolynomialInProof_58 (o : AllData) : PureShimura.mvPolynomialInProof_2.SubringAddSubgroupCondition :=
  mvPolynomialInProof_281 o (lieInProof_11 o) (lieInProof_10 o)
theorem mvPolynomialInProof_66 (o : AllData) : PureShimura.mvPolynomialInProof_2.BasisDifferentiableCondition :=
  mvPolynomialInProof_277 o (lieInProof_11 o) (lieInProof_10 o) (mvPolynomialInProof_58 o)
theorem hcMinCanonicalHeights (_o : AllData) : SiegelModularVarieties.S2Impl :=
  SiegelModularVarieties.hcMin_2
theorem canonicalHeightsMvPolynomial_2 (o : AllData) : PureShimura.F.RelBoundSubmoduleSubmoduleCondition :=
  PureShimura.TorCondition.addBoundSubmoduleBound (hcMinCanonicalHeights o) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin o) (findFindLie o)
theorem canonicalHeightsMvPolynomial (o : AllData) : PureShimura.F.IsCompactRelBoundCondition :=
  PureShimura.TorCondition.isCompactRelBound (canonicalHeights_7 o) (lieLieTheor_2 o) (lieHcMin o) (mvPolynomialInProof_66 o) (canonicalHeightsMvPolynomial_2 o)
theorem mvPolynomialInProof_279 (_o : AllData) : PureShimura.mvPolynomialInProof_2.BaseConditionMinpolyIdentity_2 :=
  PureShimura.mvPolynomialInProof_2.differentiableMulVecLin
theorem mvPolynomialInProof_48 (o : AllData) : PureShimura.mvPolynomialInProof_2.CastGtContinuousOnCondition :=
  mvPolynomialInProof_279 o (mvPolynomialInProof_58 o) (mvPolynomialInProof_66 o)
theorem mvPolynomialLieCondition (_o : AllData) : PureShimura.mvPolynomialInProof_2.LieCondition_3 :=
  PureShimura.mvPolynomialInProof_2.lieCondition_2
theorem mvPolynomialInProof_231 (o : AllData) : PureShimura.mvPolynomialInProof_2.BaseConditionMinpolyIdentity :=
  mvPolynomialLieCondition o (lieInProof_11 o) (lieInProof_10 o) (lieLieTheor o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_66 o)
theorem mvPolynomialInProof_272 (_o : AllData) : PureShimura.mvPolynomialInProof_2.MeasureNNRealCondition :=
  PureShimura.mvPolynomialInProof_2.detLog
theorem mvPolynomialInProof_195 (o : AllData) : PureShimura.mvPolynomialInProof_2.IsCompactSpanBoundCondition :=
  mvPolynomialInProof_272 o (mvPolynomialInProof_66 o)
theorem subringInProof_125 (_o : AllData) : PureShimura.AutomorphicForms.SubmoduleCanonicalHeightsCondition :=
  PureShimura.AutomorphicForms.Y.addBoundVarAtlas
theorem lieLieTheor_3 (_o : AllData) : PureShimura.N.SubfieldCountableCondition :=
  PureShimura.L.comapIdentityConnectedComponentIn
theorem lieInProof_14 (_o : AllData) : PureShimura.Lie.MatrixIsHomogeneousCondition :=
  PureShimura.L.lieInProof_9
theorem lieInProof_19 (_o : AllData) : PureShimura.Lie.PtsTailGtCondition :=
  PureShimura.L.lieInProof_13
theorem subringInProof_46 (o : AllData) : PureShimura.AutomorphicForms.BasisAevalIdentityCondition :=
  PureShimura.AutomorphicForms.P.coneEqZero_2 (lieTheor o) (lieLieTheor_3 o) (lieInProof_11 o) (lieInProof_10 o) (lieInProof_14 o) (lieInProof_19 o)
theorem subringLie_2 (_o : AllData) : OptimalSubvarieties.UniformizingMaps.IsOpenDifferentiableOnCondition_2 :=
  OptimalSubvarieties.UniformizingMaps.Q.differentiableAtGtFderiv
theorem subringLie (o : AllData) : PureShimura.MonodromyFramework.BasisDifferentiableCondition :=
  PureShimura.MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.subringInProof_26 (lieInProof_11 o) (lieInProof_10 o) (subringLie_2 o)
theorem subringInProof_52 (o : AllData) : PureShimura.AutomorphicForms.SubalgebraCastGtCondition :=
  PureShimura.AutomorphicForms.P.addBoundIdeal (subringInProof_46 o) (subringLie o) (canonicalHeights_7 o)
theorem subringSubmodule (o : AllData) : PureShimura.AutomorphicForms.submoduleInProof_10 :=
  PureShimura.AutomorphicForms.P.submoduleInProof_199 (subringInProof_46 o) (lieTheor o) (lieLieTheor_3 o) (lieInProof_11 o) (subringLie o) (canonicalHeights_7 o)
theorem subringInProof_133 (_o : AllData) : PureShimura.AutomorphicForms.CanonicalHeightsSubmoduleCondition :=
  PureShimura.AutomorphicForms.Y.redSubring
theorem schemeSettingHcHbase (_o : AllData) : SiegelModularVarieties.SubmoduleIsHomogeneousCondition :=
  SiegelModularVarieties.SchemeSettingImpl.minLeLeft
theorem schemeSettingCoefficientNorm (_o : AllData) : SiegelModularVarieties.TendstoFilterCondition :=
  SiegelModularVarieties.zmultiplesInProof
theorem mvPolynomialHcMin (_o : AllData) : SiegelModularVarieties.NumberFieldIndepConditionCondition :=
  SiegelModularVarieties.kroneckerMapInProof
theorem lieTheorSubring (o : AllData) : PureShimura.SubmoduleIsHomogeneousCondition :=
  PureShimura.R.polynomialIdentityEqIdeal (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o) (mvPolynomialHcMin o) (hcMinCoefficientNorm o)
theorem lieTheorSubring_3 (_o : AllData) : PureShimura.N.IsProbabilityMeasureCondition :=
  PureShimura.N.MatchScalarsInterMemTheory.fixedFieldMemIcc
theorem lieTheorSubring_2 (o : AllData) : PureShimura.N.NumberFieldSubmoduleCondition :=
  lieTheorSubring_3 o (lieTheor o) (lieLieTheor_3 o)
theorem subringInProof_107 (o : AllData) : PureShimura.AutomorphicForms.MinpolyIdentitySliceCondition :=
  PureShimura.N.AndSelfIffIsComplOrthogonalIffTheory.subringInProof_84 (lieTheor o) (lieLieTheor_3 o) (lieTheorSubring_2 o) (lieLieTheor o)
theorem subringInProof_138 (o : AllData) : PureShimura.AutomorphicForms.CastGtCardCondition :=
  PureShimura.AutomorphicForms.P.addBoundNonnegOfMulNonnegLeft (subringInProof_46 o) (subringLie o)
theorem subringInProof_87 (_o : AllData) : PureShimura.AutomorphicForms.IsCompactIsOpenCondition :=
  PureShimura.InvariantKernel.H.matrixInProof_30
theorem subringInProof_128 (_o : AllData) : PureShimura.AutomorphicForms.UltrafilterFilterCondition_2 :=
  PureShimura.N.endInProof.subringInProof_99
theorem subringInProof_136 (o : AllData) : PureShimura.AutomorphicForms.SubringExtCastGtCondition :=
  PureShimura.AutomorphicForms.G.powEqRange (lieInProof_11 o) (lieInProof_10 o) (lieLieTheor_3 o) (subringInProof_46 o)
theorem subringInProof_88 (o : AllData) : PureShimura.AutomorphicForms.SubmoduleSubmoduleSubringCondition :=
  PureShimura.AutomorphicForms.B.mvPolynomialCondInr (lieInProof_11 o) (lieTheor o) (lieLieTheor_3 o) (canonicalHeights_7 o) (subringInProof_46 o) (subringInProof_52 o) (subringInProof_138 o) (subringInProof_87 o) (subringInProof_128 o) (subringInProof_107 o) (subringInProof_136 o)
theorem subringInProof_123 (o : AllData) : PureShimura.AutomorphicForms.SubmoduleSubmoduleMinpolyIdentity :=
  subringInProof_133 o (lieTheorSubring o) (lieTheor o) (lieLieTheor_3 o) (lieTheorSubring_2 o) (subringInProof_107 o) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin o) (canonicalHeightsMvPolynomial_2 o) (subringInProof_46 o) (subringInProof_52 o) (subringInProof_88 o) (subringInProof_87 o)
theorem metricBallSubring (_o : AllData) : SiegelModularVarieties.CardBallCondition :=
  SiegelModularVarieties.metricBall_2
theorem subringInProof_115 (o : AllData) : PureShimura.AutomorphicForms.FinrankSubmoduleCondition_2 :=
  PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.finOfFinite (metricBallSubring o)
theorem subringSubringSubmodule (o : AllData) : PureShimura.F.SubringLinearIndependentCondition :=
  subringInProof_125 o (lieLieTheor o) (subringInProof_52 o) (subringSubmodule o) (subringInProof_123 o) (subringInProof_115 o)
theorem submoduleMatrixCanonicalHeights_2 (o : AllData) : PureShimura.F.MinpolyIdentityMvPolynomialCondition :=
  PureShimura.TorCondition.primeFull (subringSubringSubmodule o)
theorem submoduleMatrixCanonicalHeights (o : AllData) : PureShimura.CharZeroFamCondition :=
  PureShimura.TorCondition.vanishingIdealIff (submoduleMatrixIdealCondition o) (submoduleMatrix_59 o) (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin o) (canonicalHeightsMvPolynomial o) (mvPolynomialInProof_66 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_231 o) (mvPolynomialInProof_195 o) (submoduleMatrixCanonicalHeights_2 o)
theorem canonicalHeightsSubgroupZMod_2 (o : AllData) : PureShimura.F.LieArithmeticActionCondition :=
  PureShimura.TorCondition.mulIdentityAndCongrRight (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin o) (submoduleMatrixCanonicalHeights o)
theorem subgroupZMod_54 (_o : AllData) : PureShimura.AdelicGaloisAction.CountableConditionCondition :=
  PureShimura.AdelicGaloisAction.CountGeneralPositionCondition.addBoundLieClosure_3
theorem lieCanonicalHeights_2 (o : AllData) : PureShimura.F.LieValuationPrimesCondition :=
  PureShimura.L.valuationPrimesSubmoduleSubmodule (lieInProof_11 o) (lieInProof_10 o) (lieLieTheor o) (lieLieTheor_2 o)
theorem canonicalHeightsSubgroupZMod (o : AllData) : PureShimura.F.C2Impl :=
  PureShimura.RelAevalAllRelData.mulVecLinLeAntisymm (canonicalHeights_7 o) (lieLieTheor o) (lieCanonicalHeights_2 o) (lieHcMin o)
theorem subgroupZModModel (_o : AllData) : PureShimura.AdelicGaloisAction.modelInProof_2 :=
  PureShimura.AdelicGaloisAction.matrixEqZero_4
theorem subgroupZMod_21 (_o : AllData) : PureShimura.AdelicGaloisAction.K :=
  PureShimura.AdelicGaloisAction.k
theorem mvPolynomialInProof_251 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsSubringCondition :=
  PureShimura.mvPolynomialInProof_2.evalGt
theorem mvPolynomialInProof_288 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsSubMembership_2 :=
  PureShimura.mvPolynomialInProof_2.iffClosedForms
theorem mvPolynomialInProof_286 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsSubringCondition_2 :=
  PureShimura.mvPolynomialInProof_2.ackBound
theorem mvPolynomialInProof_75 (o : AllData) : PureShimura.mvPolynomialInProof_2.PrimrecPrimrecRelCondition_2 :=
  mvPolynomialInProof_286 o (canonicalHeights_7 o) (subringInProof_46 o) (mvPolynomialInProof_58 o)
theorem mvPolynomialInProof_68 (o : AllData) : PureShimura.mvPolynomialInProof_2.SubMembershipClosedCondition :=
  mvPolynomialInProof_288 o (canonicalHeights_7 o) (mvPolynomialInProof_66 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_75 o)
theorem mvPolynomialCanonicalHeights (o : AllData) : PureShimura.CharZeroFamCondition_2 :=
  mvPolynomialInProof_251 o (canonicalHeights_7 o) (mvPolynomialInProof_68 o)
theorem subgroupZMod_46 (o : AllData) : PureShimura.AdelicGaloisAction.MvPolynomialAlgebraicNumbers :=
  PureShimura.AdelicGaloisAction.MvPolynomialBallCondition.coeffEqConstantCoeff (mvPolynomialCanonicalHeights o) (subgroupZModModel o)
theorem lieSubringLie (o : AllData) : PureShimura.MonodromyFramework.CharZeroCardCondition :=
  PureShimura.MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.isIntegralIdeal (lieInProof_11 o) (lieInProof_10 o) (lieInProof_14 o) (subringLie_2 o)
theorem lieSubring (o : AllData) : PureShimura.MonodromyFramework.SubringMatrixCondition :=
  PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory.analyticAtLeTrans (lieInProof_11 o) (lieInProof_10 o) (lieSubringLie o)
theorem subringInProof_96 (o : AllData) : PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.CastGtAtTopCondition :=
  PureShimura.AutomorphicForms.P.addBoundSubring_2 (subringInProof_46 o) (lieTheor o) (lieLieTheor_3 o) (lieInProof_11 o) (subringLie o) (canonicalHeights_7 o)
theorem subringInProof_102 (o : AllData) : PureShimura.AutomorphicForms.ComputableUniformlyCondition :=
  PureShimura.AutomorphicForms.Y.uniformPoints_21 (lieLieTheor_3 o) (subringInProof_46 o)
theorem subringInProof_137 (o : AllData) : PureShimura.AutomorphicForms.Y.SubmoduleSubmoduleSubMembership :=
  PureShimura.AutomorphicForms.Y.redSubMembership (lieTheorSubring o) (lieLieTheor_3 o) (canonicalHeights_7 o) (lieHcMin o) (canonicalHeightsMvPolynomial_2 o) (subringInProof_46 o) (subringInProof_52 o) (subringInProof_88 o)
theorem subringInProof_70 (o : AllData) : PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.SubMembershipArithmeticAction :=
  PureShimura.AutomorphicForms.Y.inlBoth (subringInProof_137 o)
theorem subringInProof_127 (o : AllData) : PureShimura.AutomorphicForms.IsDomainIsIntegrallyClosedCondition :=
  PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.conclusionInProof (submoduleMatrixIdealCondition o) (submoduleMatrix_44 o) (submoduleMatrix_59 o) (subringInProof_115 o)
theorem subringInProof_120 (o : AllData) : PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.LinearIndependentMvPolynomial :=
  PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.singleMembershipToSubmodule (submoduleMatrixIdealCondition o) (subringInProof_115 o) (subringInProof_127 o)
theorem subringInProof_106 (o : AllData) : PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.CardLinearIndependentCondition :=
  PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.addBoundMvPolynomial_2 (lieTheor o) (canonicalHeights_7 o) (lieLieTheor o) (subringLie o) (lieSubringLie o) (lieSubring o) (subringInProof_52 o) (subringInProof_96 o) (subringInProof_87 o) (subringInProof_102 o) (subringInProof_123 o) (subringInProof_70 o) (subringInProof_120 o)
theorem subringSubgroupZMod (o : AllData) : PureShimura.SubringBaseCondition :=
  PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition.algebraMapIdentity (subringInProof_106 o)
theorem subgroupZMod_58 (o : AllData) : PureShimura.AdelicGaloisAction.ClosedEvalDistinctCondition :=
  PureShimura.AdelicGaloisAction.MvPolynomialBallCondition.totalDegreeEqTrace (submoduleMatrixCoefficientNorm_3 o) (mvPolynomialCanonicalHeights o) (subgroupZModModel o)
theorem mvPolynomialInProof_259 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsBaseCondition_2 :=
  PureShimura.mvPolynomialInProof_2.comapDistinct
theorem mvPolynomialInProof_79 (o : AllData) : PureShimura.mvPolynomialInProof_2.OneCardCondition :=
  mvPolynomialInProof_259 o (canonicalHeights_7 o)
theorem subgroupZMod_57 (o : AllData) : PureShimura.AdelicGaloisAction.logHeightDistinct :=
  PureShimura.AdelicGaloisAction.MvPolynomialBallCondition.ofNatCond (subringSubgroupZMod o) (mvPolynomialCanonicalHeights o) (submoduleMatrixCanonicalHeights o) (lieHcMin o) (canonicalHeightsMvPolynomial o) (mvPolynomialInProof_79 o) (subgroupZModModel o)
theorem uniformBounds_53 (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleConditionUniformBounds :=
  PureShimura.MonodromyFramework.uniformBounds_29
theorem allDataKeyHconn_2 (_o : AllData) : OptimalSubvarieties.UniformizingMaps.MvPolynomialElimCardCondition :=
  OptimalSubvarieties.UniformizingMaps.elimMvPolynomial_2
theorem allDataKeyHconn_3 (_o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_15 :=
  PureShimura.MonodromyFramework.mulGtDenSym
theorem allDataKeyHconn (o : AllData) : PureShimura.MonodromyFramework.IdealMvPolynomialCondition_16 :=
  PureShimura.MonodromyFramework.elimConditionHcoordEach (submoduleMatrixIdealCondition o)
theorem centerInvariantSubmoduleMatrix (_o : AllData) : PureShimura.MonodromyFramework.HImageDisjointSubringCondition :=
  PureShimura.MonodromyFramework.keyHconn
theorem idealConditionIdealCondition (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.U1Impl :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hfInProof
theorem submoduleMatrixIdealCondition_5 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.U2Impl :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.analyticAtMemSingleton
theorem centerInvariantSubmoduleMatrix_2 (_o : AllData) : PureShimura.MonodromyFramework.HImageDisjointSubfieldCondition :=
  PureShimura.MonodromyFramework.centerInvariant
theorem submoduleMatrix_69 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_9 :=
  PureShimura.MonodromyFramework.submoduleMatrix_74
theorem allDataLoc (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_3 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleBasisOfPid
theorem hImageDisjointSubmoduleMatrix (_o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_9 :=
  PureShimura.MonodromyFramework.hconnLocSubmoduleMatrix_2
theorem hImageDisjointSubmoduleMatrix_2 (_o : AllData) : PureShimura.MonodromyFramework.MvPolynomialSubgroupCondition_6 :=
  PureShimura.MonodromyFramework.hconnLocSubmoduleMatrix
theorem hImageDisjoint_2 (o : AllData) : PureShimura.MonodromyFramework.hImageDisjoint :=
  centerInvariantSubmoduleMatrix_2 o (idealConditionIdealCondition o) (submoduleMatrix_69 o) (allDataLoc o) (hImageDisjointSubmoduleMatrix o) (hImageDisjointSubmoduleMatrix_2 o)
theorem subgroupSubring_2 (o : AllData) : PureShimura.MonodromyFramework.MvPolynomialIsConnectedCondition_2 :=
  centerInvariantSubmoduleMatrix o (idealConditionIdealCondition o) (submoduleMatrixIdealCondition_5 o) (hImageDisjoint_2 o)
theorem subgroupSubring (o : AllData) : PureShimura.MonodromyFramework.SubringSubmoduleConditionCondition_2 :=
  PureShimura.MonodromyFramework.FderivConstAddOfLinearEquivTheory.subgroupZMod_3 (idealConditionIdealCondition o)
theorem subgroupInProof_49 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.DifferentiableOnMapsToCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.huPairIdentity
theorem subringInProof_139 (o : AllData) : PureShimura.AutomorphicForms.MapsToAnalyticOnNhdCondition :=
  PureShimura.MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.subringInProof_42 (lieInProof_11 o) (lieInProof_10 o) (subringLie_2 o) (subgroupInProof_49 o)
theorem subgroupSubringSubring (o : AllData) : PureShimura.MonodromyFramework.SubringSubmoduleConditionCondition :=
  subgroupSubring o (subringInProof_139 o)
theorem submoduleCondition_17 (o : AllData) : PureShimura.MonodromyFramework.SubmoduleCondition_7 :=
  PureShimura.MonodromyFramework.optionEquivLeftEqZero (canonicalHeights_7 o) (lieCanonicalHeights_2 o) (subgroupSubring_2 o) (subgroupSubringSubring o)
theorem lieUniformBounds (o : AllData) : PureShimura.MonodromyFramework.UniformBoundsMatrixCondition :=
  PureShimura.MonodromyFramework.mvPolynomialLeValuationSubring (lieInProof_11 o)
theorem uniformBoundsUniformBounds (_o : AllData) : OptimalSubvarieties.UniformizingMaps.IsOpenConvexCondition_2 :=
  OptimalSubvarieties.UniformizingMaps.P.analyticAtAnalyticAtConst
theorem uniformBounds_32 (o : AllData) : PureShimura.MonodromyFramework.UniformBoundsImpl :=
  lieUniformBounds o (uniformBoundsUniformBounds o) (allDataKeyHconn_2 o) (lieSubringLie o)
theorem uniformBoundsSubringLie (o : AllData) : PureShimura.TorCondition :=
  uniformBounds_53 o (subringLie o) (lieSubringLie o) (allDataKeyHconn_2 o) (allDataKeyHconn_3 o) (allDataKeyHconn o) (submoduleCondition_17 o) (uniformBounds_32 o)
theorem canonicalHeightsMvPolynomial_4 (o : AllData) : PureShimura.F.IsOpenSubmoduleSubmoduleCondition :=
  PureShimura.TorCondition.isOfFinAddOrderInProof (canonicalHeights_7 o) (lieLieTheor_2 o) (lieHcMin o) (mvPolynomialInProof_66 o) (canonicalHeightsMvPolynomial o)
theorem subgroupZMod_52 (o : AllData) : PureShimura.AdelicGaloisAction.matrixLeSubmodule :=
  PureShimura.AdelicGaloisAction.MvPolynomialBallCondition.ofNatCond_2 (lieLieTheor o) (lieCanonicalHeights_2 o) (canonicalHeightsSubgroupZMod o) (subgroupZModModel o)
theorem subgroupZMod_63 (o : AllData) : PureShimura.AdelicGaloisAction.evalNeEvalEval :=
  PureShimura.AdelicGaloisAction.MvPolynomialBallCondition.dvdRflAlg (subringSubgroupZMod o) (mvPolynomialCanonicalHeights o) (uniformBoundsSubringLie o) (submoduleMatrixCanonicalHeights o) (lieCanonicalHeights_2 o) (canonicalHeightsMvPolynomial_4 o) (mvPolynomialInProof_48 o) (subgroupZModModel o) (subgroupZMod_58 o) (subgroupZMod_57 o) (subgroupZMod_52 o)
theorem subgroupZMod_31 (o : AllData) : PureShimura.AdelicGaloisAction.TorsionValuationSubringCondition :=
  PureShimura.AdelicGaloisAction.MvPolynomialBallCondition.addBound_2 (subringSubgroupZMod o) (submoduleMatrixCanonicalHeights o) (lieLieTheor o) (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (lieHcMin o) (canonicalHeightsMvPolynomial o) (canonicalHeightsSubgroupZMod o) (subgroupZMod_21 o) (subgroupZModModel o) (subgroupZMod_58 o) (subgroupZMod_57 o) (subgroupZMod_63 o)
theorem subgroupZMod_49 (_o : AllData) : PureShimura.AdelicGaloisAction.ModelSubmoduleCondition_4 :=
  PureShimura.AdelicGaloisAction.CountGeneralPositionCondition.hyCen
theorem subgroupZMod_37 (_o : AllData) : PureShimura.AdelicGaloisAction.SubgroupZModCondition :=
  PureShimura.AdelicGaloisAction.prodEqZero
theorem subgroupZMod_14 (_o : AllData) : PureShimura.AdelicGaloisAction.MvPolynomialSubgroupCondition :=
  PureShimura.AdelicGaloisAction.hMulEqZero_9.oneLtLog
theorem subgroupZMod_22 (_o : AllData) : PureShimura.AdelicGaloisAction.divisorsImageImage :=
  PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition.pderivEqTotalDegree
theorem subgroupZMod_17 (o : AllData) : PureShimura.AdelicGaloisAction.SubMembershipMemPtsCondition :=
  PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition.mvPolynomialPolynomial (lieTheor o) (canonicalHeights_7 o)
theorem subgroupZModSubmonoid (o : AllData) : PureShimura.AdelicGaloisAction.submonoidInProof_3 :=
  PureShimura.AdelicGaloisAction.ShimuraDatumOperations.pm (subgroupZMod_17 o)
theorem subgroupZMod_27 (o : AllData) : PureShimura.AdelicGaloisAction.BaseClosedCondition :=
  PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition.baseEvalGt (lieTheor o) (subringInProof_46 o) (canonicalHeights_7 o) (subringSubgroupZMod o) (mvPolynomialCanonicalHeights o)
theorem subgroupZModSubmodule_2 (o : AllData) : PureShimura.AdelicGaloisAction.submoduleInProof_14 :=
  PureShimura.AdelicGaloisAction.ShimuraDatumOperations.evalIdentity_12 (subgroupZMod_22 o) (subgroupZModSubmonoid o) (subgroupZMod_27 o) (subgroupZModModel o)
theorem subgroupZMod_43 (_o : AllData) : PureShimura.AdelicGaloisAction.RankMulVecLinCondition :=
  PureShimura.AdelicGaloisAction.traceDivisibility_2
theorem subgroupZMod_42 (_o : AllData) : PureShimura.AdelicGaloisAction.SubalgebraSubmoduleSubmodule :=
  PureShimura.AdelicGaloisAction.hMulEqZero_9.subringSubtype
theorem subgroupZModTypCondition (_o : AllData) : PureShimura.AdelicGaloisAction.TypCondition :=
  PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition.canonicalHeights_4
theorem subgroupZMod_30 (o : AllData) : PureShimura.AdelicGaloisAction.PairSubalgebraCondition :=
  PureShimura.AdelicGaloisAction.ShimuraDatumOperations.evalDistinctEqComapSubmodule (subgroupZModModel o) (subgroupZMod_31 o) (subgroupZMod_42 o) (subgroupZModTypCondition o)
theorem subgroupZMod_62 (_o : AllData) : PureShimura.AdelicGaloisAction.SubsemiringDepMatrixCondition_4 :=
  PureShimura.AdelicGaloisAction.ShimuraDatumOperations.specIdentity_2
theorem subgroupZModYPairCondition (o : AllData) : PureShimura.AdelicGaloisAction.YPairCondition :=
  PureShimura.AdelicGaloisAction.ShimuraDatumOperations.existsDetNatAbs (subgroupZModModel o) (subgroupZMod_43 o) (subgroupZMod_14 o) (subgroupZMod_42 o) (subgroupZMod_30 o) (subgroupZMod_62 o)
theorem subgroupZMod_51 (_o : AllData) : PureShimura.AdelicGaloisAction.PolynomialInjOnCondition :=
  PureShimura.AdelicGaloisAction.SplittingFieldNormalBasisTheory.aevalIdentity_3
theorem subgroupZMod_34 (o : AllData) : PureShimura.AdelicGaloisAction.NumberFieldSubfieldCondition_2 :=
  PureShimura.AdelicGaloisAction.ExistsEvalEqIffExistsEqMulSelfTheory.normLeN (subgroupZMod_51 o)
theorem subgroupZMod_41 (o : AllData) : PureShimura.AdelicGaloisAction.SubringSubmoduleConditionCondition :=
  PureShimura.AdelicGaloisAction.CountGeneralPositionCondition.subgroupZMod_3 (subgroupZModModel o) (subgroupZMod_37 o) (subgroupZModYPairCondition o) (subgroupZMod_34 o)
theorem subgroupZMod_24 (o : AllData) : PureShimura.AdelicGaloisAction.MinpolyIdentityPderivDivisibility :=
  PureShimura.AdelicGaloisAction.Ab.injInd (lieInProof_11 o) (lieInProof_10 o) (lieLieTheor o)
theorem subgroupZMod_33 (o : AllData) : PureShimura.AdelicGaloisAction.SubringPderivDivisibilityCondition :=
  PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory.disjointCen (lieTheor o) (lieLieTheor o) (subringInProof_52 o) (subringSubringSubmodule o) (lieSubringLie o) (lieSubring o) (subgroupZModModel o)
theorem subgroupZMod_20 (o : AllData) : PureShimura.AdelicGaloisAction.SL :=
  PureShimura.AdelicGaloisAction.Ab.idealInProof (lieInProof_11 o) (lieInProof_10 o) (subringInProof_46 o) (subringLie o) (lieSubringLie o) (subgroupZMod_62 o)
theorem subgroupZMod_44 (o : AllData) : PureShimura.AdelicGaloisAction.UltrafilterDerivationCondition :=
  PureShimura.AdelicGaloisAction.Ab.aevalNeElim (subringInProof_46 o) (subringLie o) (canonicalHeights_7 o) (subgroupZModModel o) (subgroupZMod_24 o) (subgroupZMod_33 o) (subgroupZMod_20 o)
theorem subgroupZMod_50 (o : AllData) : PureShimura.AdelicGaloisAction.MeasurableSpaceMeasureCondition_2 :=
  PureShimura.AdelicGaloisAction.CountGeneralPositionCondition.matrixIdentityOneLeMulOfOneLeOfOne (subgroupZModModel o) (subgroupZMod_37 o) (subgroupZModSubmodule_2 o) (subgroupZModYPairCondition o) (subgroupZMod_34 o) (subgroupZMod_44 o)
theorem subgroupZMod_19 (o : AllData) : PureShimura.F.CardMvPolynomialCondition :=
  subgroupZMod_49 o (subgroupZModModel o) (subgroupZMod_21 o) (subgroupZMod_37 o) (subgroupZMod_14 o) (subgroupZModSubmodule_2 o) (subgroupZMod_41 o) (subgroupZMod_50 o)
theorem subgroupZModSubgroup (o : AllData) : PureShimura.LieValuationPrimesCondition_2 :=
  subgroupZMod_54 o (lieLieTheor o) (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (lieHcMin_2 o) (lieHcMin_3 o) (canonicalHeightsSubgroupZMod o) (subgroupZModModel o) (subgroupZMod_21 o) (subgroupZMod_46 o) (subgroupZMod_31 o) (subgroupZMod_19 o)
theorem subgroupZModSubgroup_2 (o : AllData) : PureShimura.IsDomainFiniteTypeCondition :=
  subgroupZMod_65 o (powerSeriesCoefficientNorm o) (subgroupInProof_33 o) (canonicalHeights_7 o) (lieHcMin_2 o) (lieHcMin o) (lieHcMin_3 o) (findFindLie o) (canonicalHeightsSubgroupZMod_2 o) (mvPolynomialInProof_48 o) (lieTheorSubring o) (submoduleMatrixCanonicalHeights o) (subgroupZModSubgroup o)
theorem subringCount (o : AllData) : PureShimura.AnalyticAtFderivCondition :=
  PureShimura.AutomorphicForms.B.existsSubmoduleDual (subringInProof_128 o)
theorem countCount (_o : AllData) : PureShimura.N.onePosMvPolynomial :=
  PureShimura.N.EventuallyNhdsIffBallGermTheory.countImpl
theorem countInProof_5 (_o : AllData) : SiegelModularVarieties.CountImpl.ClosureAnalyticAtCondition :=
  SiegelModularVarieties.CountImpl.keyNotExists
theorem sliceLieTheor (_o : AllData) : PureShimura.N.SubringSubringExtCondition :=
  PureShimura.N.IsNilpotentMulLeftMapNhdsEqOfEquivTheory.slice
theorem lieTheorHsRange (o : AllData) : PureShimura.N.SubringExtCondition :=
  sliceLieTheor o (lieTheor o) (lieLieTheor_3 o) (lieTheorSubring_2 o)
theorem hsRangeCountCount (_o : AllData) : PureShimura.N.AnalyticOnNhdMetricCondition :=
  PureShimura.N.ThickeningClosedBallGeneralizedTheory.valuationLePow
theorem hsRangeCountCount_2 (_o : AllData) : PureShimura.N.AnalyticOnNhdMetricCondition_2 :=
  PureShimura.N.ThickeningClosedBallGeneralizedTheory.hsRange
theorem countCountCount (o : AllData) : PureShimura.IsAlgClosedIdealCondition :=
  countCount o (countInProof_5 o) (submoduleMatrixHselfUnfold o) (lieLieTheor_3 o) (lieTheorSubring_2 o) (lieTheorHsRange o) (hsRangeCountCount o) (hsRangeCountCount_2 o)
theorem submoduleMatrix_68 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_43
theorem coefficientNormHselfUnfold (_o : AllData) : SiegelModularVarieties.ElimPolynomialCondition :=
  SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.embInProof
theorem submoduleMatrix_93 (o : AllData) : PureShimura.MonodromyFramework.SubmoduleConditionUniformBounds_2 :=
  PureShimura.MonodromyFramework.subringCore (submoduleMatrix_68 o) (coefficientNormHselfUnfold o)
theorem topLieAllData (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleSubmonoidMatrixCondition :=
  PureShimura.MonodromyFramework.submoduleMatrixElimCondition
theorem topLie (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleSubmonoidMatrixCondition_2 :=
  PureShimura.MonodromyFramework.matrixElimDenSym
theorem topLie_4 (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleSubmonoidMatrixCondition_3 :=
  PureShimura.MonodromyFramework.memSubmoduleHcoordEach
theorem topLie_2 (_o : AllData) : PureShimura.MonodromyFramework.SubringPullCondition :=
  PureShimura.MonodromyFramework.elimConditionElimCondition
theorem topLie_3 (o : AllData) : PureShimura.MonodromyFramework.HImageDisjointAckConditionCondition :=
  PureShimura.MonodromyFramework.top (lieCanonicalHeights_2 o) (lieInProof_11 o) (lieInProof_10 o)
theorem subringLieInlInr (o : AllData) : PureShimura.MonodromyFramework.BallSubmoduleSubmoduleCondition :=
  PureShimura.MonodromyFramework.FderivConstAddOfLinearEquivTheory.rowIdentity (subringLie o)
theorem inlInrSubring (_o : AllData) : PureShimura.MonodromyFramework.InlInrSubringCondition :=
  PureShimura.MonodromyFramework.mulEqPosDef
theorem inlInr_41 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.inlInr_2 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.R.inlInr_30
theorem subringInProof_114 (o : AllData) : PureShimura.AutomorphicForms.AtTopDetCondition :=
  PureShimura.AutomorphicForms.P.addBoundSubring (subringInProof_46 o) (lieTheor o) (lieLieTheor_3 o) (lieInProof_11 o) (subringLie o) (canonicalHeights_7 o)
theorem elimCondition_4 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.ElimCondition_3 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.elimCondition_2
theorem allDataFderivGt (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.PolynomialMvPolynomialCondition_4 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.fractionRingMvPolynomial
theorem hcoordEach_6 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.hcoordEach :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hcoordEach_4
theorem allDataHsurjHball (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.NumberFieldLamCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.R.isDomainMvPolynomial
theorem hscalarInProof_4 (_o : AllData) : PureShimura.MonodromyFramework.hscalarImpl :=
  PureShimura.MonodromyFramework.hscalarInProof_2
theorem hcoordEachHscalar (o : AllData) : PureShimura.MonodromyFramework.MatrixOptCondition :=
  PureShimura.MonodromyFramework.coeffNeEval (elimCondition_4 o) (allDataFderivGt o) (hcoordEach_6 o) (allDataHsurjHball o) (hscalarInProof_4 o)
theorem inlInrLieTheor (o : AllData) : PureShimura.MonodromyFramework.ClosureIsPreconnectedCondition :=
  inlInrSubring o (idealConditionIdealCondition o) (submoduleMatrixIdealCondition_5 o) (inlInr_41 o) (lieTheor o) (lieLieTheor_3 o) (subringInProof_114 o) (lieSubringLie o) (lieSubring o) (hcoordEachHscalar o)
theorem submoduleMatrixSubringLie (o : AllData) : PureShimura.SequenceOfBlowupsCondition :=
  submoduleMatrix_93 o (subringLie o) (topLieAllData o) (topLie o) (topLie_4 o) (topLie_2 o) (submoduleCondition_17 o) (topLie_3 o) (subringLieInlInr o) (uniformBounds_32 o) (inlInrLieTheor o)
theorem coefficientNormHselfUnfold_5 (_o : AllData) : SiegelModularVarieties.CharZeroMvPolynomialCondition_3 :=
  SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.intermediateFieldAdjoin_2
theorem coefficientNormHselfUnfold_2 (o : AllData) : SiegelModularVarieties.MvPolynomialSubmoduleCondition :=
  SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.elimHGdefMap (coefficientNormHselfUnfold_5 o) (coefficientNormHselfUnfold o)
theorem submoduleConditionLieTheor (o : AllData) : PureShimura.F.LieCastCondition :=
  PureShimura.SubmoduleCondition_4.linearIndependentIff (coefficientNormHselfUnfold_2 o) (lieLieTheor o) (lieLieTheor_2 o) (lieTheor o) (lieLieTheor_3 o)
theorem submoduleConditionSpanIff (o : AllData) : PureShimura.F.T2Impl :=
  PureShimura.SubmoduleCondition_4.spanIff (lieLieTheor o) (lieHcMin_2 o) (lieTheor o) (lieLieTheor_3 o) (submoduleMatrixCanonicalHeights o) (submoduleMatrixSubringLie o) (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (submoduleMatrix_29 o) (canonicalHeightsSubgroupZMod_2 o) (submoduleConditionLieTheor o)
theorem submoduleConditionSubringCount (o : AllData) : PureShimura.NumberFieldSubmoduleCondition :=
  PureShimura.SubmoduleCondition_4.replaceThreePos (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin_2 o) (submoduleMatrixCanonicalHeights o) (lieTheorSubring o) (subringCount o) (findLie o) (countCountCount o) (canonicalHeightsSubgroupZMod_2 o) (submoduleConditionSpanIff o)
theorem mvPolynomialInProof_330 (_o : AllData) : PureShimura.mvPolynomialInProof_2.SubmoduleMatrixBinaryPolynomial :=
  PureShimura.mvPolynomialInProof_2.mulEqDiagonal
theorem submoduleMatrix_38 (o : AllData) : SiegelModularVarieties.F.submoduleMatrix_16 :=
  SiegelModularVarieties.F.submoduleMatrix_57 (submoduleMatrix_29 o)
theorem submoduleMatrix_40 (o : AllData) : SiegelModularVarieties.F.SubgroupClosedCondition :=
  SiegelModularVarieties.F.submoduleMatrix_54 (submoduleMatrix_29 o)
theorem mvPolynomialInProof_265 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsCondition_4 :=
  PureShimura.mvPolynomialInProof_2.vEqZero
theorem mvPolynomialInProof_69 (o : AllData) : PureShimura.mvPolynomialInProof_2.MatrixIsHomogeneousCondition :=
  mvPolynomialInProof_265 o (canonicalHeights_7 o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_48 o)
theorem mvPolynomialInProof_261 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsSubgroupCondition :=
  PureShimura.mvPolynomialInProof_2.mvPolynomialEqAeval_2
theorem mvPolynomialInProof_268 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsBaseCondition :=
  PureShimura.mvPolynomialInProof_2.isIntegralToSubring
theorem mvPolynomialInProof_248 (_o : AllData) : PureShimura.mvPolynomialInProof_2.SubmoduleMatrixBaseCondition :=
  PureShimura.mvPolynomialInProof_2.bMemV
theorem mvPolynomialInProof_164 (o : AllData) : PureShimura.mvPolynomialInProof_2.BaseConditionDistBoundCondition :=
  mvPolynomialInProof_248 o (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (lieLieTheor o) (submoduleMatrixCanonicalHeights o)
theorem mvPolynomialInProof_289 (_o : AllData) : PureShimura.mvPolynomialInProof_2.CanonicalHeightsPolynomialCondition :=
  PureShimura.mvPolynomialInProof_2.int
theorem mvPolynomialInProof_190 (o : AllData) : PureShimura.mvPolynomialInProof_2.MvPolynomialTopCondition :=
  mvPolynomialInProof_289 o (canonicalHeights_7 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_75 o)
theorem mvPolynomialInProof_278 (_o : AllData) : PureShimura.mvPolynomialInProof_2.PolynomialMvPolynomialCondition_12 :=
  PureShimura.mvPolynomialInProof_2.inlAeval
theorem mvPolynomialInProof_233 (o : AllData) : PureShimura.mvPolynomialInProof_2.UniformBoundsGeneralPosition :=
  mvPolynomialInProof_268 o (submoduleMatrixIdealCondition o) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (canonicalHeightsMvPolynomial o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_66 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_75 o) (mvPolynomialInProof_231 o) (mvPolynomialInProof_195 o) (mvPolynomialInProof_164 o) (mvPolynomialInProof_190 o) (mvPolynomialInProof_278 o)
theorem mvPolynomialInProof_136 (o : AllData) : PureShimura.mvPolynomialInProof_2.SubringCharZeroCondition_3 :=
  mvPolynomialInProof_261 o (canonicalHeights_7 o) (lieLieTheor o) (mvPolynomialInProof_75 o) (mvPolynomialInProof_68 o) (mvPolynomialInProof_233 o)
theorem mvPolynomialSubmoduleMatrix (o : AllData) : PureShimura.BaseSubalgebraCondition :=
  (mvPolynomialInProof_330 o (submoduleMatrix_29 o) (submoduleMatrix_38 o) (submoduleMatrix_40 o) (submoduleMatrixHselfUnfold o) (binaryPolynomial_2 o) (canonicalHeights_7 o) (lieLieTheor o) (lieHcMin o) (submoduleMatrixCanonicalHeights o) (mvPolynomialCanonicalHeights o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_68 o) (mvPolynomialInProof_69 o) (mvPolynomialInProof_136 o)).2
theorem subgroupZMod_79 (_o : AllData) : PureShimura.AdelicGaloisAction.CanonicalHeightsModelCondition :=
  PureShimura.AdelicGaloisAction.CountGeneralPositionCondition.baseRed
theorem subgroupZMod_40 (_o : AllData) : PureShimura.AdelicGaloisAction.SubmoduleSubmoduleCondition_2 :=
  PureShimura.AdelicGaloisAction.hMulEqZero_9.isUnitEqResidue
theorem subgroupZMod_35 (_o : AllData) : PureShimura.AdelicGaloisAction.LieCastCondition :=
  PureShimura.AdelicGaloisAction.hMulEqZero_9.linearIndependentIff
theorem subgroupZModHscalar (_o : AllData) : PureShimura.AdelicGaloisAction.hscalarImpl :=
  PureShimura.AdelicGaloisAction.f3Impl
theorem subgroupZMod_25 (o : AllData) : PureShimura.AdelicGaloisAction.ValuationPrimesExpSymCondition :=
  PureShimura.AdelicGaloisAction.CountGeneralPositionCondition.addBound_52 (subgroupZModHscalar o) (lieLieTheor o) (subgroupZModModel o) (subgroupZMod_21 o) (subgroupZMod_46 o) (subgroupZMod_31 o)
theorem subgroupZMod_36 (o : AllData) : PureShimura.AdelicGaloisAction.T2Impl :=
  PureShimura.AdelicGaloisAction.CountGeneralPositionCondition.spanIff (canonicalHeightsSubgroupZMod o) (subgroupZModModel o) (subgroupZMod_21 o) (subgroupZMod_37 o) (subgroupZMod_46 o) (subgroupZMod_31 o) (subgroupZModSubmodule_2 o) (subgroupZMod_41 o) (subgroupZMod_25 o)
theorem subgroupZModMatrixCondition (_o : AllData) : PureShimura.AdelicGaloisAction.MatrixCondition_3 :=
  PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition.smImpl
theorem mvPolynomialHcMin_2 (_o : AllData) : SiegelModularVarieties.matrixInProof_59 :=
  SiegelModularVarieties.matrixInProof_150
theorem subgroupZMod_59 (o : AllData) : PureShimura.AdelicGaloisAction.BSImpl :=
  PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory.powIdentity_2 (mvPolynomialHcMin_2 o) (mvPolynomialHcMin o) (hcMinCoefficientNorm o)
theorem subgroupZMod_47 (o : AllData) : PureShimura.AdelicGaloisAction.SpanBoundArithmeticActionCondition :=
  PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory.t3Impl (findLie o) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (lieHcMin o) (subgroupZMod_14 o) (subgroupZModMatrixCondition o) (subgroupZMod_59 o)
theorem hcoordEach_3 (_o : AllData) : ThetaFunctions.hcoordEach :=
  OptimalSubvarieties.EffectiveLieBounds.pairEqBase
theorem subgroupZMod_23 (o : AllData) : PureShimura.AdelicGaloisAction.ArithmeticActionSpanBoundCondition :=
  PureShimura.AdelicGaloisAction.CountGeneralPositionCondition.univPiFinset (hcoordEach_3 o)
theorem subgroupZMod_38 (o : AllData) : PureShimura.AdelicGaloisAction.PrimesIntegralIdentityCondition :=
  PureShimura.AdelicGaloisAction.CountGeneralPositionCondition.ltOfLeOfNeSubAddCancel (canonicalHeights_7 o) (lieLieTheor o) (lieCanonicalHeights_2 o) (lieHcMin o)
theorem subgroupZMod_56 (o : AllData) : PureShimura.AdelicGaloisAction.PrimesSubCondition :=
  PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory.powBoundInProof_10 (lieTheorSubring o) (findLie o) (canonicalHeights_7 o) (lieLieTheor_2 o) (lieHcMin o) (subgroupZModMatrixCondition o) (subgroupZMod_38 o)
theorem subgroupZModFindLie (o : AllData) : GivenLeafTheory.SubgroupZModCanonicalHeights :=
  GivenLeafTheory.specTop (subgroupZMod_79 o) (lieTheorSubring o) (findLie o) (canonicalHeights_7 o) (lieHcMin o) (subgroupZModModel o) (subgroupZMod_40 o) (subgroupZMod_35 o) (subgroupZMod_36 o) (subgroupZMod_47 o) (subgroupZMod_23 o) (subgroupZMod_38 o) (subgroupZMod_56 o)
theorem subgroupZMod_66 (_o : AllData) : PureShimura.AdelicGaloisAction.SubIffCondition :=
  PureShimura.AdelicGaloisAction.CountGeneralPositionCondition.mulVecIdentity
theorem subIff_31 (_o : AllData) : SiegelModularVarieties.MumfordTateBounds.AddValuationWithTopCondition :=
  SiegelModularVarieties.MumfordTateBounds.finrankPosTransLe
theorem subgroupZModSubIff (o : AllData) : PureShimura.NumberFieldDifferentiableOnCondition_2 :=
  subgroupZMod_66 o (subIff_31 o) (canonicalHeightsSubgroupZMod_2 o) (subgroupZMod_38 o)
theorem lieSubringLie_3 (o : AllData) : GivenLeafTheory.DomIntegralIdentityFinFaceData :=
  GivenLeafTheory.compactnessRegSpecialise (submoduleMatrixSubgroup_2 o) (subgroupZModSubgroup_2 o) (submoduleConditionSubringCount o) (mvPolynomialSubmoduleMatrix o) (subgroupZModFindLie o) (subgroupZModSubIff o)
theorem topSubgroup (_o : AllData) : PureShimura.Top.subgroupInProof_44 :=
  PureShimura.Top.GraphEqRangeProdTopTheory.subgroupInProof_83
theorem topInProof_38 (_o : AllData) : PureShimura.Top.LiePtsConditionCondition :=
  PureShimura.Top.U.decInjectiveIdentity
theorem liePtsCondition (o : AllData) : PureShimura.Lie.PtsCondition :=
  PureShimura.LT.fullEqSingle (lieHcMin_3 o) (allDataHcomapRange o)
theorem topInProof_51 (o : AllData) : PureShimura.Top.PtsMatrixCondition_2 :=
  PureShimura.LT.A.mvPolynomialIdentity_4 (powerSeriesCoefficientNorm o)
theorem lieInProof_53 (o : AllData) : PureShimura.Lie.PtsMatrixCondition :=
  PureShimura.Top.algebraMapIdentity_23 (topInProof_51 o)
theorem lieMatrixCondition (_o : AllData) : PureShimura.Lie.MatrixCondition_9 :=
  PureShimura.Lie.matrixCondition_25
theorem topInProof_36 (o : AllData) : PureShimura.Top.MatrixLieCondition :=
  PureShimura.Top.U.mulEqSubring (lieInProof_11 o)
theorem topInProof_41 (_o : AllData) : PureShimura.Top.LieFullCondition :=
  PureShimura.LT.M.iSupConstSubsingleton
theorem topInProof_50 (_o : AllData) : PureShimura.Top.NumberFieldFinrankCondition_2 :=
  PureShimura.Top.TopAdjoinIUnionTheory.factorialBound
theorem topInProof_46 (_o : AllData) : PureShimura.Top.UpdateFielCondition :=
  PureShimura.Top.U.prodIdentity_2
theorem lieInProof_27 (_o : AllData) : PureShimura.Lie.IsAlgClosedCharZeroCondition_3 :=
  PureShimura.LT.A.move
theorem topInProof_35 (o : AllData) : PureShimura.Top.LieFinrankCondition :=
  PureShimura.Top.U.up (lieInProof_11 o) (topInProof_51 o) (lieInProof_27 o)
theorem topInProof_33 (o : AllData) : PureShimura.Top.MatrixSubmoduleCondition_3 :=
  topInProof_38 o (lieInProof_11 o) (lieInProof_10 o) (liePtsCondition o) (lieInProof_53 o) (lieMatrixCondition o) (topInProof_36 o) (topInProof_41 o) (topInProof_50 o) (topInProof_46 o) (topInProof_35 o)
theorem topInProof_34 (o : AllData) : PureShimura.Top.IdealMvPolynomialCondition_3 :=
  PureShimura.Top.NnnormPosNotIsPrimeIffTheory.ringHomBound (binaryPolynomialSubmoduleMatrix o) (powerSeriesCoefficientNorm o) (hcoordEach_3 o)
theorem subgroupZMod_48 (o : AllData) : PureShimura.AdelicGaloisAction.PtsFullCondition :=
  PureShimura.AdelicGaloisAction.ShimuraDatumOperations.matrixEqCard (powerSeriesCoefficientNorm o) (subgroupInProof_33 o) (lieLieTheor_2 o) (lieHcMin_2 o) (lieHcMin_3 o) (subgroupZMod_19 o) (mvPolynomialInProof_48 o) (subringSubgroupZMod o) (mvPolynomialCanonicalHeights o) (submoduleMatrixCanonicalHeights o) (subgroupZMod_27 o) (subgroupZModTypCondition o)
theorem topInProof_40 (o : AllData) : PureShimura.Top.SubalgebraFinrankCondition :=
  PureShimura.Top.LieFibTheory.ringHomEqSupport (topInProof_34 o) (lieHcMin_3 o) (subgroupZMod_22 o) (subgroupZMod_17 o) (subgroupZModTypCondition o) (subgroupZMod_14 o) (subgroupZMod_48 o)
theorem topInProof_44 (o : AllData) : PureShimura.Top.MatrixSubgroupCondition :=
  PureShimura.Top.MemGraphIffEqAddNegOfAddEqTheory.leRflSubMembership (lieTheorSubring o) (findLie o) (canonicalHeights_7 o) (lieLieTheor o) (lieHcMin o)
theorem coefficientNormInProof_6 (_o : AllData) : SiegelModularVarieties.coefficientNormImpl :=
  SiegelModularVarieties.coefficientNormInProof_2
theorem hselfUnfoldAllData (_o : AllData) : SiegelModularVarieties.ModelSequenceOfBlowupsCondition :=
  SiegelModularVarieties.submoduleIdentityLie
theorem hselfUnfold_2 (_o : AllData) : SiegelModularVarieties.LieSubmoduleCondition :=
  SiegelModularVarieties.submoduleInProof_102
theorem hselfUnfold_3 (_o : AllData) : SiegelModularVarieties.LieSubmoduleSubmoduleCondition :=
  SiegelModularVarieties.hselfUnfold
theorem mvPolynomialAllData (_o : AllData) : SiegelModularVarieties.LieValuationPrimesCondition :=
  SiegelModularVarieties.hNHselfUnfold
theorem mvPolynomialInProof_62 (_o : AllData) : SiegelModularVarieties.LieSubmoduleSubmoduleCondition_3 :=
  SiegelModularVarieties.submoduleCoefficientNorm
theorem mvPolynomialHcMin_3 (_o : AllData) : SiegelModularVarieties.SymplecticGroupSubDepCondition :=
  SiegelModularVarieties.isUnitDet_5
theorem allDataHselfUnfold (_o : AllData) : SiegelModularVarieties.SubmoduleFinrankCondition :=
  SiegelModularVarieties.analyticAtValuationSubring
theorem coefficientNormHselfUnfold_7 (o : AllData) : SiegelModularVarieties.ContainsSpecialLinearCardCondition :=
  SiegelModularVarieties.cardSIdentity (coefficientNormInProof_6 o) (allDataHselfUnfold o) (hselfUnfold_2 o)
theorem mvPolynomialInProof_171 (_o : AllData) : SiegelModularVarieties.mvPolynomialInProof_18 :=
  SiegelModularVarieties.mvPolynomialInProof_101
theorem schemeSettingSubmoduleMatrix_2 (_o : AllData) : SiegelModularVarieties.SubringBaseCondition :=
  SiegelModularVarieties.SchemeSettingImpl.baseInProof_3
theorem schemeSettingCoefficientNorm_2 (_o : AllData) : SiegelModularVarieties.FromBlocksCondition :=
  SiegelModularVarieties.SchemeSettingImpl.dvdTransHL
theorem coefficientNormInProof_7 (o : AllData) : SiegelModularVarieties.FromBlocksUCondition :=
  SiegelModularVarieties.ThetaGaloisAction.coefficientNormInProof_22 (coefficientNormInProof_6 o) (schemeSettingCoefficientNorm o) (schemeSettingSubmoduleMatrix_2 o) (schemeSettingCoefficientNorm_2 o)
theorem coefficientNormSchemeSetting (o : AllData) : SiegelModularVarieties.CoreConditionToRCondition :=
  SiegelModularVarieties.ThetaGaloisAction.fderivIdentityTgt (coefficientNormInProof_6 o)
theorem subIff_57 (_o : AllData) : SiegelModularVarieties.MumfordTateBounds.NumberFieldDifferentiableOnCondition_2 :=
  SiegelModularVarieties.MumfordTateBounds.mulVecIdentity
theorem subIff_28 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.MinpolyIdentitySubDepCondition :=
  SiegelModularVarieties.MumfordTateBounds.T.impLieMem (coefficientNormInProof_6 o) (allDataHselfUnfold o) (hselfUnfoldAllData o) (hselfUnfold_2 o) (hselfUnfold_3 o) (mvPolynomialAllData o) (mvPolynomialInProof_62 o)
theorem subIff_75 (_o : AllData) : SiegelModularVarieties.MumfordTateBounds.FullConditionSubmonoidCondition :=
  SiegelModularVarieties.MumfordTateBounds.baseRed_2
theorem subIff_42 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.oneBound_21 :=
  SiegelModularVarieties.MumfordTateBounds.inrLeCard (coefficientNormInProof_6 o)
theorem subIff_32 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.StdIntermediateFieldCondition :=
  SiegelModularVarieties.MumfordTateBounds.jSquaredOneApply (coefficientNormInProof_6 o) (schemeSettingSubmoduleMatrix_2 o) (subIff_42 o)
theorem subIff_88 (_o : AllData) : SiegelModularVarieties.MumfordTateBounds.HasDerivAtCondition_2 :=
  SiegelModularVarieties.MumfordTateBounds.hasDerivAtGtEval
theorem fullConditionSubmodule (_o : AllData) : ThetaFunctions.D0Impl :=
  ThetaFunctions.finrankStrictBound
theorem fullConditionSubmodule_2 (_o : AllData) : ThetaFunctions.MatrixIntermediateFieldCondition_2 :=
  ThetaFunctions.D.mulIdentityCardGtLe
theorem fullCondition_30 (_o : AllData) : ThetaFunctions.FullCondition :=
  OptimalSubvarieties.ThetaValueBounds.fullCondition_21
theorem coefficientNormSubmoduleMatrix_2 (o : AllData) : SiegelModularVarieties.CoreConditionRingEquivCondition :=
  SiegelModularVarieties.ThetaGaloisAction.srcTgt (coefficientNormInProof_6 o) (schemeSettingCoefficientNorm o)
theorem submoduleMatrix_132 (_o : AllData) : ThetaFunctions.submoduleMatrix_10 :=
  ThetaFunctions.submoduleMatrix_30
theorem subgroupZMod_74 (o : AllData) : ThetaFunctions.MatrixIntermediateFieldCondition :=
  ThetaFunctions.MvPolynomialSubgroupCondition_7 (submoduleMatrix_132 o)
theorem subIffSubmonoid (o : AllData) : SiegelModularVarieties.MumfordTateBounds.submonoidInProof :=
  SiegelModularVarieties.MumfordTateBounds.cartanMatrixIdentity (schemeSettingSubmoduleMatrix_2 o) (coefficientNormInProof_7 o) (coefficientNormSubmoduleMatrix_2 o) (subIff_32 o) (subgroupZMod_74 o)
theorem subfieldInProof_54 (_o : AllData) : ThetaFunctions.subfieldInProof_4 :=
  ThetaFunctions.pairIdentity
theorem subIff_48 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.idealMvPowerSeries_3 :=
  SiegelModularVarieties.MumfordTateBounds.univIdentity_2 (coefficientNormInProof_6 o) (coefficientNormSchemeSetting o) (subfieldInProof_54 o)
theorem conjHcHbase (_o : AllData) : SiegelModularVarieties.CountableConditionCondition :=
  SiegelModularVarieties.colIdentityMemValuationSubring.conj
theorem hcHbaseSchemeSetting (_o : AllData) : SiegelModularVarieties.SubmoduleMatrixSpanBoundCondition_3 :=
  SiegelModularVarieties.hcHbase
theorem submoduleMatrix_99 (_o : AllData) : SiegelModularVarieties.submoduleMatrix_10 :=
  SiegelModularVarieties.submoduleMatrix_30
theorem submoduleMatrixCoefficientNorm_4 (o : AllData) : SiegelModularVarieties.EtaleCoordinatesIsOpenCondition :=
  hcHbaseSchemeSetting o (schemeSettingSubmoduleMatrix_2 o) (schemeSettingHcHbase o) (submoduleMatrix_99 o)
theorem allDataSubmoduleMatrix (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.NumberFieldIsCMCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.symOfApply
theorem allDataIdealCondition (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealConditionIsOpenCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.arithmeticActionSym
theorem idealConditionAllData (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition :=
  allDataIdealCondition o (idealConditionIdealCondition o)
theorem submoduleMatrix_39 (_o : AllData) : SiegelModularVarieties.submoduleMatrix_4 :=
  SiegelModularVarieties.submoduleMatrix_24
theorem allDataHnormalHc (_o : AllData) : SiegelModularVarieties.LieVanishingIdealCondition :=
  SiegelModularVarieties.monInProof
theorem hnormalHcAllData (_o : AllData) : SiegelModularVarieties.IsCompactSpanBoundCondition :=
  SiegelModularVarieties.hnormalHc
theorem idealCondition_3 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.LamAlgebraicNumbersCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.mulIdentityOfReal
theorem idealConditionIdealCondition_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrixIdealCondition_2 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.symPosDef
theorem idealCondition_2 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealCondition :=
  idealConditionIdealCondition_2 o (idealConditionIdealCondition o) (idealCondition_3 o) (allDataSubmoduleMatrix o)
theorem idealCondition_15 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IsOpenIsConnectedCondition_3 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.memBallSelfToFun
theorem idealConditionInlInr_3 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IsOpenIsConnectedCondition_4 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submodulePushNeg
theorem idealConditionInlInr (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSingleIdentityCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.toFunOfReal
theorem idealConditionInlInr_2 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleOfRealCondition :=
  idealConditionInlInr o (idealCondition_3 o)
theorem expSummableAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_7 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.expSummable
theorem allDataInrSummable (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSymCondition_4 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.symGtSymDistinct
theorem inrSummableAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.AnalyticOnNhdUnivCondition_3 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.inrSummable
theorem allDataHstabCard_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.AnalyticOnNhdUnivCondition_2 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.continuousOnUnivContinuousOn
theorem allDataHstabCard_3 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealConditionSubmoduleCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.carrierMulMem
theorem allDataHstabCard (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealConditionIntermediateField :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.idealConditionGam
theorem hstabCardAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IntermediateFieldInrSubmodule :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.inrIntermediateField
theorem hstabCard_3 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SymInrSubmoduleCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.overSpecHv
theorem hstabCard_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SymSubmoduleCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hrestInrSubmodule
theorem hstabCard_4 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SpanBoundArithmeticActionCondition_2 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.spanUnivDen
theorem hstabCard_5 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleMatrixSpanBoundCondition_2 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hstabCard
theorem allDataLocHcard (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleMatrixIdealCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleSpanBound
theorem locHcardAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.LieSubringCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.locHcard
theorem allDataFullSwap (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixSpanBoundCondition_2 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.lieAlgebraSymplectic
theorem fullSwapAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleMatrixSubmoduleCondition_3 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.fullSwap
theorem hstabHcAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleMatrixMatrixCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hstabHc
theorem allDataDenSym_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleMatrixInlInrCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.spanBoundSym
theorem denSymSubmoduleMatrix_4 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixSubmoduleCondition_8 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.denSym_2
theorem submoduleMatrix_108 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixInjectiveCondition_2 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleDet_2
theorem submoduleMatrixIdealCondition_11 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.InlInrSpanBoundCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_70
theorem submoduleMatrixIdealCondition_9 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.InlInrSubringCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.maxIdentityMulPos
theorem submoduleMatrixIdealCondition_3 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSymCondition :=
  ((SiegelModularVarieties.SequenceOfBlowupsCondition.locConn (coefficientNormSubmoduleMatrix_2 o) (submoduleMatrixCoefficientNorm_4 o) (submoduleMatrix_39 o) (allDataHnormalHc o) (hnormalHcAllData o) (idealConditionIdealCondition o) (idealCondition_3 o) (allDataSubmoduleMatrix o) (idealConditionAllData o) (idealCondition_2 o) (idealCondition_15 o) (idealConditionInlInr_3 o) (idealConditionInlInr_2 o) (inlInr_41 o) (expSummableAllData o) (allDataInrSummable o) (inrSummableAllData o) (allDataHstabCard_2 o) (allDataHstabCard_3 o) (allDataHstabCard o) (hstabCardAllData o) (hstabCard_3 o) (hstabCard_2 o) (hstabCard_4 o) (hstabCard_5 o) (allDataLocHcard o) (locHcardAllData o) (allDataFullSwap o) (fullSwapAllData o) (hstabHcAllData o) (allDataDenSym_2 o) (denSymSubmoduleMatrix_4 o) (submoduleMatrix_108 o) (submoduleMatrixIdealCondition_11 o) (submoduleMatrixIdealCondition_9 o)).2).2
theorem submoduleMatrixIdealCondition_8 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.AlgebraicNumbersIsCMCondition :=
  ((SiegelModularVarieties.SequenceOfBlowupsCondition.locConn (coefficientNormSubmoduleMatrix_2 o) (submoduleMatrixCoefficientNorm_4 o) (submoduleMatrix_39 o) (allDataHnormalHc o) (hnormalHcAllData o) (idealConditionIdealCondition o) (idealCondition_3 o) (allDataSubmoduleMatrix o) (idealConditionAllData o) (idealCondition_2 o) (idealCondition_15 o) (idealConditionInlInr_3 o) (idealConditionInlInr_2 o) (inlInr_41 o) (expSummableAllData o) (allDataInrSummable o) (inrSummableAllData o) (allDataHstabCard_2 o) (allDataHstabCard_3 o) (allDataHstabCard o) (hstabCardAllData o) (hstabCard_3 o) (hstabCard_2 o) (hstabCard_4 o) (hstabCard_5 o) (allDataLocHcard o) (locHcardAllData o) (allDataFullSwap o) (fullSwapAllData o) (hstabHcAllData o) (allDataDenSym_2 o) (denSymSubmoduleMatrix_4 o) (submoduleMatrix_108 o) (submoduleMatrixIdealCondition_11 o) (submoduleMatrixIdealCondition_9 o)).2).1
theorem analyticAtAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SymCondition_2 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.analyticAtInProof_6
theorem submoduleMatrixAllData_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealConditionMatrixCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.idealConditionHopen
theorem submoduleMatrix_100 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealConditionBlockDiagonalCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.idealConditionMatrix
theorem submoduleMatrix_105 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.BlockDiagonalMatrixCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.toFunBlockDiagonal
theorem submoduleMatrix_83 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixPosDefCondition_5 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.isHermitianIsHermitian
theorem submoduleMatrix_90 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_31 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_62
theorem subgroupInProof_56 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_5 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.mulGt_7
theorem subgroupInProof_59 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.DifferentiableOnMapsToCondition_2 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.htLeAntisymm
theorem subgroupInProof_62 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.subgroupInProof_36 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.subgroupInProof_51
theorem allDataHconnKey (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialIsConnectedCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.isPathConnectedIsConnected
theorem allDataHconnKey_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_11 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.H.isPreconnectedLoc
theorem hconnKeyAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_14 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.H.hconnKey
theorem allDataHaveIConvex (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_19 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.H.memBallSelfSwap
theorem haveIConvexAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_18 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.H.haveIConvex
theorem allDataLoc_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.existsBoundOfContinuousOnMap :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.idealConditionHopen_2
theorem locAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubgroupMvPolynomialCondition_3 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.locInProof_24
theorem allDataHpSubmodule (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_32 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.mvPolynomialEval_13
theorem allDataHpSubmodule_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_27 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.mvPolynomialEval_12
theorem hpSubmoduleHconnRange (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealConditionMvPolynomialCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hpSubmodule
theorem hconnRange_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealConditionSubgroupCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hconnCast
theorem hconnRangeIdealCondition_4 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_55 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleMatrix_64
theorem hconnRangeIdealCondition_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubgroupLieSubalgebraCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.lieSubalgebraIff
theorem hconnRangeIdealCondition_3 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleConditionSubgroupCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hconnRange
theorem idealConditionSubmoduleMatrix (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleCondition_7 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleCondition_10 (idealConditionIdealCondition o) (analyticAtAllData o) (idealCondition_3 o) (allDataSubmoduleMatrix o) (allDataIdealCondition o) (idealConditionIdealCondition_2 o) (submoduleMatrixAllData_2 o) (submoduleMatrix_100 o) (submoduleMatrix_105 o) (submoduleMatrix_83 o) (submoduleMatrix_90 o) (subgroupInProof_56 o) (subgroupInProof_59 o) (subgroupInProof_49 o) (subgroupInProof_62 o) (allDataHconnKey o) (allDataHconnKey_2 o) (hconnKeyAllData o) (allDataHaveIConvex o) (haveIConvexAllData o) (allDataLoc o) (allDataLoc_2 o) (locAllData o) (allDataHpSubmodule o) (allDataHpSubmodule_2 o) (hpSubmoduleHconnRange o) (hconnRange_2 o) (hconnRangeIdealCondition_4 o) (idealCondition_15 o) (idealConditionInlInr_3 o) (hconnRangeIdealCondition_2 o) (hconnRangeIdealCondition_3 o)
theorem idealCondition_8 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealConditionCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.ackBoundHconn
theorem idealCondition_10 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleIdealConditionCondition :=
  submoduleMatrixAllData_2 o (idealConditionIdealCondition o) (idealCondition_3 o) (idealCondition_2 o)
theorem idealCondition_13 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.AddSubgroupCardCondition :=
  hconnKeyAllData o (idealConditionAllData o)
theorem idealCondition_12 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_38 :=
  hpSubmoduleHconnRange o (idealCondition_2 o) (idealCondition_13 o)
theorem allDataSubmoduleMatrix_3 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.LieSubalgebraSubmoduleCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleSpanInduction_3
theorem idealConditionCoefficientNorm_5 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.TopologicalSpaceSubmoduleCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleExistsIsCompl
theorem idealConditionDenSym (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.BallDifferentiableOnCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleSubSelf
theorem idealConditionDenSym_3 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_20 :=
  idealCondition_8 o (idealCondition_3 o) (idealCondition_2 o) (idealCondition_10 o) (idealCondition_12 o) (allDataSubmoduleMatrix_3 o) (idealConditionCoefficientNorm_5 o) (idealConditionDenSym o)
theorem denSymSubmoduleMatrix_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_21 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.denSym
theorem denSym_4 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialEvalCondition_15 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.polynomialDerivative_2
theorem allDataDenSym (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.addSubgroupToAffine :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.analyticAtAnalyticAt
theorem denSymAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.AnalyticAtInjectiveCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hleftInProof
theorem denSymSubmoduleMatrix (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleCharZeroCondition_2 :=
  denSym_4 o (allDataDenSym o) (denSymAllData o)
theorem denSym_3 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.ZeroLocusCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.elimFiniteSubcoverMemI
theorem denSym_5 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialEvalCondition_12 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.mvPolynomialEval_7
theorem denSymSubmoduleMatrix_3 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialEvalCondition_16 :=
  denSym_3 o (denSymSubmoduleMatrix o) (denSym_5 o)
theorem submoduleMatrixHcoordEach_2 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialAlgebraicNumbers :=
  denSymSubmoduleMatrix_2 o (idealConditionAllData o) (denSymSubmoduleMatrix o) (denSymSubmoduleMatrix_3 o)
theorem submoduleMatrix_109 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_7 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.connectedComponentInSubsetMem
theorem submoduleMatrixHcoordEach (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition :=
  submoduleMatrix_109 o (idealConditionAllData o)
theorem hcoordEach_10 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.HscalarEmptyCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.eqEmptyOrNonemptyLoc
theorem hsurjHballAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.HscalarIdealCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hsurjHball
theorem fillHnormAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealMvPolynomialCondition_27 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.fillHnorm
theorem allDataHcardCard_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.ElimConditionHcoordEachCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.mvPolynomialZeroLocus_2
theorem allDataHcardCard (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.CardMvPolynomialCondition_2 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.evalSpanBound
theorem hcardCardAllData (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleConditionCondition_9 :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.hcardCard_3
theorem idealConditionHcoordEach_2 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleConditionUniformBounds :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.maxIdentityPairIdentity
theorem idealConditionHcoordEach (o : AllData) : SiegelModularVarieties.TorCondition :=
  SiegelModularVarieties.SequenceOfBlowupsCondition.maxIdentityPairIdentity_2 (submoduleMatrixCoefficientNorm_4 o) (submoduleMatrixIdealCondition o) (allDataSubmoduleMatrix o) (idealConditionAllData o) (submoduleMatrixIdealCondition_3 o) (submoduleMatrixIdealCondition_8 o) (idealConditionSubmoduleMatrix o) (idealConditionDenSym_3 o) (elimCondition_4 o) (allDataFderivGt o) (submoduleMatrixHcoordEach_2 o) (denSymSubmoduleMatrix_3 o) (allDataHconnKey o) (submoduleMatrixHcoordEach o) (idealCondition_13 o) (hcoordEach_10 o) (hcoordEach_6 o) (allDataHsurjHball o) (hsurjHballAllData o) (fillHnormAllData o) (allDataHcardCard_2 o) (allDataHcardCard o) (hcardCardAllData o) (idealConditionHcoordEach_2 o)
theorem coefficientNormInProof_24 (_o : AllData) : SiegelModularVarieties.LieClosureCondition :=
  SiegelModularVarieties.hselfUnfoldHcont
theorem coefficientNormInProof_29 (_o : AllData) : SiegelModularVarieties.CountableCondition :=
  SiegelModularVarieties.countableCondition
theorem coefficientNormInProof_25 (o : AllData) : SiegelModularVarieties.USymplecticGroupCondition :=
  SiegelModularVarieties.ThetaGaloisAction.uAevalIdentity (coefficientNormInProof_6 o) (schemeSettingCoefficientNorm o)
theorem coefficientNormInProof_21 (o : AllData) : SiegelModularVarieties.addSubgroupToAffine :=
  SiegelModularVarieties.colIdentityMemValuationSubring.coeffEqF (schemeSettingCoefficientNorm o) (coefficientNormInProof_25 o) (coefficientNormSchemeSetting o)
theorem submoduleMatrixAllData_3 (_o : AllData) : SiegelModularVarieties.MatrixCoreConditionCondition_2 :=
  SiegelModularVarieties.colIdentityMemValuationSubring.castMulVecLin
theorem allDataSubmoduleMatrix_5 (o : AllData) : SiegelModularVarieties.fEqFinrank :=
  SiegelModularVarieties.colIdentityMemValuationSubring.c3Impl (submoduleMatrixAllData_3 o)
theorem allDataSubmoduleMatrix_4 (_o : AllData) : SiegelModularVarieties.IsCompactRelBoundCondition :=
  SiegelModularVarieties.hselfUnfoldHcommSubmodule
theorem allDataSubmoduleMatrix_2 (_o : AllData) : SiegelModularVarieties.BallEncardCondition :=
  SiegelModularVarieties.submoduleMemInf
theorem submoduleMatrixAllData_4 (_o : AllData) : SiegelModularVarieties.BallSigCondition :=
  SiegelModularVarieties.hwHf
theorem submoduleMatrix_107 (_o : AllData) : SiegelModularVarieties.EtaleCoordinatesDifferentiableOn :=
  SiegelModularVarieties.hmapsMapsTo
theorem submoduleMatrix_85 (o : AllData) : SiegelModularVarieties.BasisAevalIdentityCondition :=
  SiegelModularVarieties.FirstCountableTopologyFirstTheory.dsimpElim (submoduleMatrixIdealCondition o)
theorem submoduleMatrix_42 (o : AllData) : SiegelModularVarieties.CharZeroCardCondition :=
  SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.submoduleMatrix_65 (submoduleMatrix_39 o)
theorem submoduleMatrixHselfUnfold_3 (o : AllData) : SiegelModularVarieties.LieSubmoduleSubmoduleCondition_6 :=
  SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.submoduleMatrix_82 (schemeSettingCoefficientNorm o) (hselfUnfold_3 o) (submoduleMatrix_39 o) (allDataSubmoduleMatrix_2 o) (submoduleMatrixAllData_4 o) (allDataHnormalHc o) (submoduleMatrix_107 o) (submoduleMatrix_59 o) (submoduleMatrix_85 o) (submoduleMatrix_42 o) (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o)
theorem coefficientNormInProof_14 (_o : AllData) : SiegelModularVarieties.InlInrCondition_2 :=
  SiegelModularVarieties.colIdentityMemValuationSubring.constantCoeffEqAdd_3
theorem coefficientNormInProof_19 (o : AllData) : SiegelModularVarieties.InlInrCondition_3 :=
  SiegelModularVarieties.ThetaGaloisAction.conclusionInProof_3 (coefficientNormInProof_6 o) (schemeSettingCoefficientNorm o) (coefficientNormInProof_7 o)
theorem coefficientNormSubmoduleMatrix_5 (o : AllData) : SiegelModularVarieties.MvPolynomialAlgebraicNumbers :=
  SiegelModularVarieties.colIdentityMemValuationSubring.coeffEqConstantCoeff (coefficientNormInProof_14 o) (coefficientNormInProof_19 o) (coefficientNormInProof_21 o)
theorem submoduleMatrixCoefficientNorm_8 (o : AllData) : SiegelModularVarieties.logHeightDistinct :=
  SiegelModularVarieties.colIdentityMemValuationSubring.ofNatCond (schemeSettingCoefficientNorm o) (mvPolynomialHcMin_3 o) (allDataSubmoduleMatrix_4 o) (submoduleMatrix_39 o) (coefficientNormSubmoduleMatrix_2 o) (coefficientNormInProof_14 o) (submoduleMatrixHselfUnfold_3 o) (coefficientNormSubmoduleMatrix_5 o) (submoduleMatrixCoefficientNorm_3 o)
theorem coefficientNormHselfUnfold_14 (_o : AllData) : SiegelModularVarieties.IsOpenSubmoduleSubmoduleCondition :=
  SiegelModularVarieties.hselfUnfoldHtrans
theorem coefficientNormHselfUnfold_6 (_o : AllData) : SiegelModularVarieties.LieToRCondition :=
  SiegelModularVarieties.toRConditionCoefficientNorm
theorem coefficientNormHselfUnfold_13 (_o : AllData) : SiegelModularVarieties.MatrixIntermediateFieldCondition :=
  SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.strongInductionOnEvenOrOdd
theorem coefficientNormHselfUnfold_11 (o : AllData) : SiegelModularVarieties.C2Impl :=
  SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.coefficientNormInProof_10 (coefficientNormInProof_6 o) (schemeSettingCoefficientNorm o) (allDataHselfUnfold o) (hselfUnfold_3 o) (mvPolynomialAllData o) (mvPolynomialHcMin_3 o) (coefficientNormHselfUnfold_6 o) (coefficientNormHselfUnfold_13 o)
theorem hselfUnfoldCoefficientNorm (o : AllData) : SiegelModularVarieties.matrixLeSubmodule :=
  SiegelModularVarieties.colIdentityMemValuationSubring.ofNatCond_2 (hselfUnfold_2 o) (mvPolynomialAllData o) (coefficientNormInProof_21 o) (coefficientNormHselfUnfold_11 o) (submoduleMatrixAllData_3 o) (allDataSubmoduleMatrix_5 o)
theorem hselfUnfoldSubmoduleMatrix (o : AllData) : SiegelModularVarieties.evalNeEvalEval :=
  SiegelModularVarieties.colIdentityMemValuationSubring.dvdRflAlg (schemeSettingCoefficientNorm o) (hselfUnfold_3 o) (mvPolynomialAllData o) (coefficientNormHselfUnfold_14 o) (submoduleMatrix_39 o) (coefficientNormSubmoduleMatrix_2 o) (submoduleMatrixHselfUnfold_3 o) (coefficientNormSubmoduleMatrix_5 o) (submoduleMatrixCoefficientNorm_8 o) (hselfUnfoldCoefficientNorm o) (submoduleMatrixCoefficientNorm_3 o)
theorem hselfUnfoldCoefficientNorm_3 (o : AllData) : SiegelModularVarieties.xMemCard :=
  SiegelModularVarieties.colIdentityMemValuationSubring.dvdRflMk (schemeSettingCoefficientNorm o) (hselfUnfold_3 o) (mvPolynomialAllData o) (mvPolynomialHcMin_3 o) (allDataSubmoduleMatrix_4 o) (submoduleMatrixHselfUnfold_3 o) (coefficientNormInProof_21 o) (coefficientNormSubmoduleMatrix_5 o) (allDataSubmoduleMatrix_5 o) (submoduleMatrixCoefficientNorm_8 o) (hselfUnfoldSubmoduleMatrix o) (submoduleMatrixCoefficientNorm_3 o)
theorem hselfUnfoldCoefficientNorm_2 (o : AllData) : SiegelModularVarieties.derivativeEqSubmodule :=
  SiegelModularVarieties.colIdentityMemValuationSubring.htFinrankBound (schemeSettingCoefficientNorm o) (hselfUnfold_3 o) (mvPolynomialAllData o) (mvPolynomialHcMin_3 o) (allDataSubmoduleMatrix_4 o) (coefficientNormInProof_21 o) (coefficientNormHselfUnfold_11 o) (allDataSubmoduleMatrix_5 o) (hselfUnfoldSubmoduleMatrix o)
theorem coefficientNormHselfUnfold_9 (o : AllData) : SiegelModularVarieties.CardMvPolynomialCondition :=
  SiegelModularVarieties.colIdentityMemValuationSubring.mkHu (coefficientNormSchemeSetting o) (coefficientNormInProof_21 o) (submoduleMatrixAllData_3 o)
theorem hselfUnfoldMvPolynomial_2 (o : AllData) : SiegelModularVarieties.LieValuationPrimesCondition_2 :=
  conjHcHbase o (submoduleMatrixCoefficientNorm_4 o) (idealConditionHcoordEach o) (hselfUnfoldAllData o) (hselfUnfold_3 o) (mvPolynomialAllData o) (mvPolynomialInProof_62 o) (coefficientNormInProof_24 o) (coefficientNormInProof_29 o) (coefficientNormInProof_21 o) (allDataSubmoduleMatrix_5 o) (hselfUnfoldCoefficientNorm_3 o) (hselfUnfoldCoefficientNorm_2 o) (coefficientNormHselfUnfold_9 o)
theorem subIff_46 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.MvPolynomialIdealCondition :=
  SiegelModularVarieties.MumfordTateBounds.continuousLinearMapInProof (mvPolynomialAllData o) (hselfUnfoldMvPolynomial_2 o) (subIff_32 o)
theorem subIffSubgroup (o : AllData) : SiegelModularVarieties.MumfordTateBounds.subgroupInProof_6 :=
  SiegelModularVarieties.MumfordTateBounds.subgroupInProof_2 (schemeSettingCoefficientNorm o) (mvPolynomialHcMin_3 o)
theorem subIffDecayLog_2 (_o : AllData) : ThetaFunctions.MvPolynomialAlgebraicNumbers :=
  ThetaFunctions.finBasisUniv
theorem subIffDecayLog (o : AllData) : ThetaFunctions.NumberFieldLamCondition :=
  ThetaFunctions.pairEqInt (subIffDecayLog_2 o)
theorem subIff_39 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.AddValuationCondition :=
  SiegelModularVarieties.MumfordTateBounds.decayLog (mvPolynomialInProof_171 o) (subIffDecayLog o)
theorem submoduleCoefficientNorm_6 (_o : AllData) : ThetaFunctions.DerivationMvPowerSeriesCondition :=
  OptimalSubvarieties.ThetaValueBounds.fullConditionValuationIdentity
theorem coefficientNormHselfUnfold_12 (_o : AllData) : SiegelModularVarieties.CoefficientNormMatrixCondition :=
  SiegelModularVarieties.minLtMin
theorem coefficientNormHselfUnfold_4 (o : AllData) : SiegelModularVarieties.LieDerivationCondition :=
  coefficientNormHselfUnfold_12 o (coefficientNormInProof_6 o) (allDataHselfUnfold o) (hselfUnfold_2 o) (mvPolynomialHcMin_2 o) (mvPolynomialHcMin o) (mvPolynomialInProof_171 o) (hcMinCoefficientNorm o)
theorem subIffHselfUnfold (_o : AllData) : ThetaFunctions.SubmoduleMatrixCondition_2 :=
  ThetaFunctions.Z.z1Impl
theorem subIff_51 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.MvPolynomialTotalDegreeCondition_6 :=
  SiegelModularVarieties.MumfordTateBounds.liftExistsNatGe (hselfUnfold_2 o) (coefficientNormHselfUnfold_4 o) (subIffHselfUnfold o)
theorem subIff_83 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.DivisorsCardCondition_3 :=
  SiegelModularVarieties.MumfordTateBounds.T.subDep_3 (hselfUnfoldAllData o) (mvPolynomialInProof_62 o) (subIff_32 o) (submoduleCoefficientNorm_6 o) (subIff_51 o) (subIff_28 o)
theorem subIff_43 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.ContainsSpecialLinearCondition :=
  subIff_75 o (schemeSettingSubmoduleMatrix_2 o) (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o) (hselfUnfold_2 o) (mvPolynomialAllData o) (subIff_32 o) (subIff_88 o) (fullConditionSubmodule o) (fullConditionSubmodule_2 o) (fullCondition_30 o) (subIffSubmonoid o) (subIff_48 o) (subIff_46 o) (subIffSubgroup o) (subIff_39 o) (subIff_28 o) (subIff_83 o)
theorem subIff_74 (_o : AllData) : SiegelModularVarieties.MumfordTateBounds.CanonicalHeightsModelCondition :=
  SiegelModularVarieties.MumfordTateBounds.baseRed
theorem hselfUnfold_6 (_o : AllData) : SiegelModularVarieties.GrpOverDetCondition :=
  SiegelModularVarieties.sIdentityIsUnitIffNeZero
theorem hselfUnfold_4 (_o : AllData) : SiegelModularVarieties.IsSymmMatrixCondition :=
  SiegelModularVarieties.addIdentity_50
theorem hselfUnfold_5 (_o : AllData) : SiegelModularVarieties.LieSubmoduleSubmoduleCondition_5 :=
  SiegelModularVarieties.coefficientNormHsDef
theorem subIff_78 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.LieCastCondition :=
  SiegelModularVarieties.MumfordTateBounds.T.linearIndependentIff (coefficientNormInProof_6 o) (allDataHselfUnfold o) (hselfUnfold_2 o) (hselfUnfold_6 o) (hselfUnfold_4 o) (hselfUnfold_5 o) (hselfUnfold_3 o)
theorem submoduleMatrix_175 (_o : AllData) : ThetaFunctions.submoduleMatrix_5 :=
  ThetaFunctions.mvPolynomialInProof
theorem subIffSubmoduleMatrix_2 (_o : AllData) : SiegelModularVarieties.MumfordTateBounds.submoduleMatrix_9 :=
  SiegelModularVarieties.MumfordTateBounds.T.k1Impl
theorem subIff_87 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.T2Impl :=
  SiegelModularVarieties.MumfordTateBounds.T.spanIff (schemeSettingCoefficientNorm o) (allDataHselfUnfold o) (hselfUnfold_2 o) (mvPolynomialAllData o) (mvPolynomialHcMin_3 o) (coefficientNormSchemeSetting o) (hselfUnfoldMvPolynomial_2 o) (submoduleMatrix_175 o) (subIffSubmoduleMatrix_2 o)
theorem subIff_71 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.IntermediateFieldCountableCondition_2 :=
  SiegelModularVarieties.MumfordTateBounds.T.hcCardGt (coefficientNormInProof_6 o) (schemeSettingCoefficientNorm o) (allDataHselfUnfold o) (hselfUnfold_2 o) (mvPolynomialHcMin_2 o) (mvPolynomialHcMin o) (mvPolynomialInProof_171 o) (hcMinCoefficientNorm o) (coefficientNormHselfUnfold_6 o)
theorem subIff_68 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.IntermediateFieldAlgebraicCondition_3 :=
  SiegelModularVarieties.MumfordTateBounds.T.derivationMulIdentity (coefficientNormInProof_6 o) (allDataHselfUnfold o) (hselfUnfoldAllData o) (hselfUnfold_3 o) (mvPolynomialInProof_62 o)
theorem subIff_73 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.SpanBoundArithmeticActionCondition :=
  SiegelModularVarieties.MumfordTateBounds.T.t3Impl (coefficientNormInProof_6 o) (schemeSettingCoefficientNorm o) (allDataHselfUnfold o) (hselfUnfoldAllData o) (hselfUnfold_2 o) (hselfUnfold_3 o) (mvPolynomialAllData o) (mvPolynomialHcMin_3 o) (mvPolynomialInProof_171 o) (hcMinCoefficientNorm o) (coefficientNormHselfUnfold_4 o) (subIff_32 o) (submoduleCoefficientNorm_6 o) (subIff_51 o) (subIff_71 o) (subIff_68 o)
theorem subIff_84 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.ArithmeticActionSpanBoundCondition :=
  SiegelModularVarieties.MumfordTateBounds.T.univPiFinset (schemeSettingCoefficientNorm o) (subIff_32 o) (hcoordEach_3 o)
theorem subIff_58 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.PrimesIntegralIdentityCondition :=
  SiegelModularVarieties.MumfordTateBounds.T.ltOfLeOfNeSubAddCancel (coefficientNormInProof_6 o) (hselfUnfoldAllData o) (mvPolynomialAllData o)
theorem subIff_80 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.PrimesSubCondition :=
  SiegelModularVarieties.MumfordTateBounds.T.powBoundInProof_10 (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o) (hselfUnfoldAllData o) (hselfUnfold_3 o) (mvPolynomialInProof_62 o) (mvPolynomialHcMin_3 o) (submoduleCoefficientNorm_6 o) (subIffSubgroup o) (subIff_51 o)
theorem subIff_76 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.ContainsSpecialLinearPderivCondition :=
  subIff_74 o (schemeSettingSubmoduleMatrix_2 o) (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o) (mvPolynomialHcMin_3 o) (coefficientNormHselfUnfold_4 o) (subIffSubmonoid o) (subIffSubgroup o) (subIff_78 o) (subIff_87 o) (subIff_73 o) (subIff_84 o) (subIff_58 o) (subIff_80 o)
theorem schemeSettingSubmoduleMatrix_4 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubIffHscalarCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.heightLeFinrank_5
theorem schemeSettingSubmoduleMatrix_3 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldSubalgebraCondition_3 :=
  SiegelModularVarieties.SchemeSettingImpl.bijOnInProof (submoduleMatrix_99 o)
theorem schemeSettingValuationBound (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldSubalgebraCondition :=
  SiegelModularVarieties.SchemeSettingImpl.sizeGtPosOfNeZero
theorem valuationBound_50 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.IntermediateFieldIsAlgClosed :=
  SiegelModularVarieties.hPowIdentity_8.valuationBound_5
theorem forAllData_3 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition :=
  SiegelModularVarieties.hPowIdentity_8.hasDerivAtEqEta (allDataHcomapRange o)
theorem forAllData_8 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.PowerSeriesSubIffCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.addPosCard
theorem forAllDataStar_4 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CanonicalHeightsPowerSeriesCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.hcomapRange
theorem forAllDataStar_3 (_o : AllData) : SiegelModularVarieties.IntegralClosureBounds.CharZeroIsAlgClosedCondition_20 :=
  SiegelModularVarieties.IntegralClosureBounds.ForAllDataInProof.subgroupSubmoduleSubgroup
theorem forAllDataStar_2 (_o : AllData) : SiegelModularVarieties.IntegralClosureBounds.CharZeroIsAlgClosedCondition_10 :=
  SiegelModularVarieties.IntegralClosureBounds.ForAllDataInProof.axImpl
theorem forAllDataStar (_o : AllData) : SiegelModularVarieties.IntegralClosureBounds.CharZeroIsAlgClosedCondition_4 :=
  SiegelModularVarieties.IntegralClosureBounds.ForAllDataInProof.star
theorem subgroupRel (_o : AllData) : SiegelModularVarieties.IntegralClosureBounds.colIdentityMemValuationSubring :=
  SiegelModularVarieties.IntegralClosureBounds.subgroupInProof_6.valuationEqOne_3
theorem relSubgroupRel (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialCardCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.I.rel (subgroupRel o) (forAllDataStar o)
theorem coefficientNormHselfUnfold_16 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_45 :=
  SiegelModularVarieties.GaloisOrbitLemmas.I.existsCharZeroIsAlgClosed_3 (relSubgroupRel o)
theorem coefficientNormHselfUnfold_17 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CanonicalHeightsCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.intCard
theorem coefficientNormIdealCondition_5 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CoefficientNormMvPolynomialCondition :=
  SiegelModularVarieties.InrInlCondition.submoduleSym
theorem coefficientNormIdealCondition_2 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SupIdentityCondition :=
  SiegelModularVarieties.InrInlCondition.addIdentityMatrixIdentity
theorem coefficientNormIdealCondition (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MapsToCondition :=
  coefficientNormIdealCondition_5 o (coefficientNormInProof_6 o) (allDataSubmoduleMatrix o) (idealCondition_2 o) (coefficientNormIdealCondition_2 o)
theorem submoduleCondition_54 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubmoduleCondition_49 :=
  SiegelModularVarieties.GaloisOrbitLemmas.submoduleCondition_4
theorem submoduleMatrixAllData (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3 :=
  allDataHconnKey_2 o (allDataHconnKey o)
theorem idealCondition_19 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.ComputableTrdegCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.boundConditionFlat
theorem hqMemSubmoduleMatrix (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.IdealConditionCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.hqMem
theorem submoduleMatrix_76 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_5 :=
  allDataHaveIConvex o (idealConditionAllData o)
theorem rootMove_2 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialIsPreconnectedCondition_3 :=
  SiegelModularVarieties.GaloisOrbitLemmas.rootMove
theorem allData_2 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubsemiringDepCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.hcardEvalGt
theorem rootMoveHrankRank_2 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.PolynomialDifferentiableCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.analyticAtMvPolynomial
theorem subgroupInProof_82 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubgroupMvPolynomialCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.pushEvalGt
theorem subgroupInProof_84 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.subgroupInProof_24 :=
  SiegelModularVarieties.GaloisOrbitLemmas.evalIsCoveringMapRestrictPreimage
theorem subgroupInProof_69 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.DimEvalCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.leDivIffMax
theorem subgroupIdealCondition (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.IsAlgClosedCharZeroCondition_3 :=
  subgroupInProof_82 o (subgroupInProof_84 o) (subgroupInProof_69 o)
theorem rootMoveHrankRank (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.TopologicalSpaceMvPolynomial_2 :=
  rootMove_2 o (allDataHconnKey o) (allData_2 o) (rootMoveHrankRank_2 o) (subgroupIdealCondition o)
theorem hrankRankSubgroup_2 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialIsPreconnectedCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.isPreconnectedOfForallPairEvalGt
theorem hrankRankSubgroup (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubgroupMvPolynomialCondition_5 :=
  SiegelModularVarieties.GaloisOrbitLemmas.hrankRank
theorem subgroupEquivPerm (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.TopologicalSpaceMvPolynomial_3 :=
  hrankRankSubgroup o (subgroupInProof_84 o) (allData_2 o)
theorem idealConditionSubmoduleMatrix_6 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubgroupCondition_17 :=
  hqMemSubmoduleMatrix o (idealCondition_2 o) (submoduleMatrix_76 o) (rootMoveHrankRank o) (hrankRankSubgroup_2 o) (subgroupEquivPerm o)
theorem moveTwoIdealCondition (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MatrixConditionCondition_12 :=
  SiegelModularVarieties.GaloisOrbitLemmas.moveTwo
theorem idealCondition_16 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MatrixConditionMulActionCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.leDivIffNcard
theorem idealConditionMatrixCondition (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.StarRingEndNcardCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.starRingEndMulConj
theorem idealConditionMatrixCondition_2 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MeasurableSpaceMeasureCondition :=
  idealCondition_16 o (idealCondition_19 o) (idealConditionMatrixCondition o)
theorem matrixConditionIdealCondition (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.DetConditionSubIffCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.intermediateFieldBoundCondition
theorem matrixCondition_50 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MatrixCondition_3 :=
  matrixConditionIdealCondition o (idealCondition_19 o)
theorem uniqLiftKeyInj (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.IdealConditionMvPolynomialCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.uniqLift
theorem keyInjHuBall (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubgroupCondition_16 :=
  SiegelModularVarieties.GaloisOrbitLemmas.keyInj
theorem huBallSubgroup (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.UniformBoundsCondition_3 :=
  SiegelModularVarieties.GaloisOrbitLemmas.huBall
theorem submoduleMatrixIdealCondition_6 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_4 :=
  haveIConvexAllData o (idealConditionAllData o) (submoduleMatrix_76 o)
theorem subgroupInProof_75 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringMatrixCondition_3 :=
  huBallSubgroup o (submoduleMatrixIdealCondition_6 o)
theorem idealConditionSubgroup_7 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubgroupCondition_42 :=
  uniqLiftKeyInj o (allDataSubmoduleMatrix o) (idealCondition_2 o) (keyInjHuBall o) (subgroupInProof_75 o)
theorem submoduleMatrixIdealCondition_13 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubgroupCondition_41 :=
  moveTwoIdealCondition o (allDataSubmoduleMatrix o) (submoduleMatrix_76 o) (idealCondition_19 o) (subgroupIdealCondition o) (idealConditionMatrixCondition_2 o) (matrixCondition_50 o) (idealConditionSubgroup_7 o)
theorem coefficientNormInProof_35 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CoefficientNormAnalyticOnNhd :=
  SiegelModularVarieties.GaloisOrbitLemmas.valuationEqOne_5
theorem coefficientNormInProof_26 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.AevalIdentityArithmeticAction :=
  coefficientNormInProof_35 o (coefficientNormInProof_6 o) (schemeSettingCoefficientNorm o)
theorem idealConditionAllData_2 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MatrixAnalyticOnNhdCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.subMemSubmodule
theorem idealCondition_18 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.AevalIdentityArithmeticAction_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.ha2Impl
theorem idealConditionCoefficientNorm_8 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.DifferentiableOnBallCondition_4 :=
  SiegelModularVarieties.GaloisOrbitLemmas.ha1Impl
theorem idealConditionCoefficientNorm_12 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.BallEqvCondition :=
  idealCondition_18 o (idealCondition_3 o) (allDataSubmoduleMatrix o) (idealCondition_2 o) (idealConditionCoefficientNorm_8 o)
theorem idealConditionCoefficientNorm_6 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.EqvSymCondition :=
  idealConditionAllData_2 o (allDataSubmoduleMatrix o) (idealCondition_2 o) (idealCondition_19 o) (idealConditionCoefficientNorm_12 o) (coefficientNormInProof_26 o)
theorem coefficientNormAevalIdentity (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubgroupCondition_24 :=
  SiegelModularVarieties.GaloisOrbitLemmas.prodEqOne
theorem coefficientNormAevalIdentity_3 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.EqvSymCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.ha3Impl
theorem coefficientNormAevalIdentity_2 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.AnalyticOnNhdMapsToCondition_7 :=
  coefficientNormAevalIdentity_3 o (idealConditionCoefficientNorm_12 o) (coefficientNormInProof_26 o)
theorem aevalIdentityCoefficientNorm (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MatrixAnalyticOnNhdCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.aevalIdentity
theorem coefficientNormIdealCondition_8 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.AnalyticOnNhdMapsToCondition_5 :=
  SiegelModularVarieties.GaloisOrbitLemmas.mapsToIdentity
theorem coefficientNormIdealCondition_9 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.AnalyticOnNhdMapsToCondition :=
  coefficientNormIdealCondition_8 o (idealConditionCoefficientNorm_12 o) (coefficientNormInProof_26 o)
theorem idealConditionCoefficientNorm_2 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.AnalyticOnNhdMapsToCondition_3 :=
  coefficientNormAevalIdentity o (allDataSubmoduleMatrix o) (idealCondition_2 o) (coefficientNormInProof_26 o) (coefficientNormAevalIdentity_2 o) (aevalIdentityCoefficientNorm o) (coefficientNormIdealCondition_9 o)
theorem colIdentitySubmodule (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubmoduleMvPolynomialCondition_4 :=
  SiegelModularVarieties.GaloisOrbitLemmas.colIdentity
theorem submoduleInProof_551 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.submoduleInProof_70 :=
  colIdentitySubmodule o (allDataSubmoduleMatrix o) (idealCondition_2 o) (submoduleMatrixIdealCondition_6 o) (keyInjHuBall o)
theorem idealConditionCoefficientNorm_15 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.PolynomialNatDegreeCondition_6 :=
  SiegelModularVarieties.GaloisOrbitLemmas.isOpenMemTarget
theorem idealConditionCoefficientNorm_17 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubgroupCondition_10 :=
  idealConditionCoefficientNorm_15 o (allDataSubmoduleMatrix o) (idealCondition_2 o) (idealConditionCoefficientNorm_12 o) (coefficientNormInProof_26 o)
theorem subgroupSubalgebraSubmodule (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.BallAlgebraicIndependentCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.DenseIInterOfIsOpenDenseIffInterTheory.adjoinEqTop
theorem equivPerm_20 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SymCondition_4 :=
  SiegelModularVarieties.GaloisOrbitLemmas.equivPerm_5
theorem equivPermTheo (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.PolynomialNatDegreeCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition.totalDegreeEqAeval_2
theorem equivPermTheo_2 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialExpCondition :=
  SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory.expLeTrans
theorem equivPermSubgroupSubalgebra (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialBallCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.normIntCast
theorem equivPermSubgroupSubalgebra_2 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialBallCondition :=
  equivPerm_20 o (allData_2 o) (equivPermTheo o) (equivPermTheo_2 o) (equivPermSubgroupSubalgebra o)
theorem injectiveMatrixSubmoduleMatrix (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SymCondition_3 :=
  SiegelModularVarieties.InrInlCondition.injectiveMatrix_14
theorem submoduleMatrixIdealCondition_12 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubgroupCondition_49 :=
  SiegelModularVarieties.InrInlCondition.sumBoundEquiv
theorem submoduleMatrixIdealCondition_7 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MatrixIdealConditionCondition :=
  submoduleMatrix_100 o (idealConditionIdealCondition o) (idealCondition_3 o) (allDataSubmoduleMatrix o) (idealCondition_2 o) (idealCondition_10 o)
theorem idealConditionCoefficientNorm_13 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubgroupCondition_45 :=
  SiegelModularVarieties.InrInlCondition.mapMulMulKroneckerMul
theorem idealConditionCoefficientNorm_10 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.KroneckerMapMatrixCondition :=
  idealConditionCoefficientNorm_13 o (idealConditionIdealCondition o) (idealCondition_2 o)
theorem idealConditionSubmoduleMatrix_2 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.NormedAddCommGroupNormedSpace_10 :=
  allDataLoc_2 o (idealConditionIdealCondition o) (idealCondition_2 o) (submoduleMatrix_69 o)
theorem subgroupInProof_58 (_o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.ModelClosedConditionCondition_2 :=
  PureShimura.MonodromyFramework.denSymHaveIConvex
theorem subgroupInProof_60 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.subgroupInProof_7 :=
  subgroupInProof_62 o (subgroupInProof_49 o)
theorem subgroupHconnRange (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_35 :=
  locAllData o (idealConditionAllData o) (submoduleMatrixIdealCondition_6 o) (subgroupInProof_60 o)
theorem subgroupHconnRange_2 (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_39 :=
  allDataHpSubmodule o (submoduleMatrixAllData o) (subgroupInProof_58 o) (subgroupHconnRange o)
theorem hconnRangeIdealCondition (o : AllData) : SiegelModularVarieties.SequenceOfBlowupsCondition.IntermediateFieldSubgroupEquiv :=
  hconnRange_2 o (idealCondition_2 o) (allDataLoc o) (idealConditionSubmoduleMatrix_2 o) (subgroupHconnRange_2 o) (allDataHpSubmodule_2 o) (idealCondition_12 o)
theorem idealConditionHselfUnfold (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubgroupCondition_50 :=
  submoduleMatrixIdealCondition_12 o (submoduleMatrixIdealCondition_7 o) (idealConditionCoefficientNorm_10 o) (hconnRangeIdealCondition o)
theorem idealConditionHselfUnfold_2 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SymMvPolynomialCondition :=
  SiegelModularVarieties.InrInlCondition.monAddBound
theorem idealConditionHselfUnfold_3 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubgroupCondition :=
  idealConditionHselfUnfold_2 o (idealCondition_2 o) (idealConditionSubmoduleMatrix o) (hconnRangeIdealCondition_2 o) (hselfUnfold_2 o)
theorem submoduleConditionIdealCondition (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubgroupCondition_3 :=
  injectiveMatrixSubmoduleMatrix o (allDataSubmoduleMatrix o) (coefficientNormIdealCondition_2 o) (coefficientNormIdealCondition o) (idealConditionHselfUnfold o) (idealConditionHselfUnfold_3 o)
theorem submoduleConditionIdealCondition_2 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubgroupCondition_36 :=
  submoduleCondition_54 o (allDataSubmoduleMatrix o) (idealCondition_2 o) (submoduleMatrixAllData o) (idealCondition_19 o) (idealConditionSubmoduleMatrix_6 o) (submoduleMatrixIdealCondition_13 o) (coefficientNormInProof_26 o) (idealConditionCoefficientNorm_6 o) (idealConditionCoefficientNorm_2 o) (submoduleInProof_551 o) (idealConditionCoefficientNorm_17 o) (subgroupSubalgebraSubmodule o) (equivPermSubgroupSubalgebra_2 o) (coefficientNormIdealCondition o) (submoduleConditionIdealCondition o)
theorem aIdentity_92 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubmonoidCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.mvPolynomialAeval_4
theorem aIdentityGramCard (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubmonoidClosureCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.vanishingIdealEqIdeal
theorem aIdentity_72 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.LinearIndependentCondition_4 :=
  SiegelModularVarieties.GaloisOrbitLemmas.aIdentity
theorem subgroupSubalgebraCanonicalHeights_2 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.LinearIndependentCondition_3 :=
  SiegelModularVarieties.GaloisOrbitLemmas.cardEqT
theorem aIdentityIdealIdentity (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CoreConditionSpanInsertCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.mvPolynomialIdentity_8
theorem aIdentity_101 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CoreConditionSpanInsertCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.G.mulIdentityOneIdentity
theorem aIdentity_106 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.LinearMapBilinFormCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.aevalEqSpan
theorem idealIdentity_71 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.LinearMapBilinFormCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.idealIdentity_2
theorem coefficientNormAIdentity_3 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CoefficientNormLieCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.G.leRflJSquared
theorem coefficientNormAIdentity_2 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CoefficientNormLieCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.G.addBoundCard_2
theorem allDataCoefficientNorm (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.FamClosureCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.G.idealIdentityCard
theorem coefficientNormAIdentity (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CoefficientNormCoreCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.G.proveClosedDistanceConstraints_2
theorem coefficientNormInProof_60 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CoefficientNormFamCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.G.residueIffSub
theorem coefficientNormInProof_43 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CoefficientNormFamCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.G.rangeInclusionGen
theorem coefficientNormInProof_41 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CoefficientNormCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.G.haveIAlgebraMap
theorem subgroupSubalgebraSubringLie (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.DifferentiableOnBallCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.algebraMapIdentity_3
theorem coefficientNormInProof_30 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.UniqCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.diagonalEqZero
theorem coefficientNormAIdentity_4 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.DifferentiableCondition_3 :=
  SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition.iSqEval
theorem opsCardCoefficientNorm (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CoefficientNormExpCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition.opsCard
theorem gramCard_5 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.FamSubmonoidCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.addBoundCard
theorem gramCardCoefficientNorm (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CoefficientNormExpCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition.gramCard_2
theorem expConditionWittVector (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.ArithmeticActionCondition_4 :=
  SiegelModularVarieties.GaloisOrbitLemmas.AddValuationCondition.propGramCard
theorem expConditionWittVector_2 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.ExpArithmeticActionCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.matrixEqArithmeticAction_2
theorem expCondition_16 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.ExpCondition_24 :=
  SiegelModularVarieties.GaloisOrbitLemmas.G.wittVector_7
theorem coefficientNormHselfUnfold_26 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.UniqCondition_3 :=
  SiegelModularVarieties.GaloisOrbitLemmas.G.valuationLtPow
theorem coefficientNormHselfUnfold_22 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.UniqCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.aMemIntermediateField
theorem coefficientNormHselfUnfold_19 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.IdealMvPolynomialCondition_8 :=
  SiegelModularVarieties.GaloisOrbitLemmas.addBoundPos (coefficientNormInProof_6 o) (schemeSettingCoefficientNorm o) (allDataHselfUnfold o) (hselfUnfoldAllData o) (hselfUnfold_2 o) (hselfUnfold_3 o) (mvPolynomialAllData o) (mvPolynomialInProof_62 o) (mvPolynomialHcMin_3 o) (coefficientNormHselfUnfold_7 o) (allDataSubmoduleMatrix o) (idealCondition_2 o) (coefficientNormIdealCondition o) (submoduleConditionIdealCondition_2 o) (idealCondition_19 o) (idealConditionCoefficientNorm_12 o) (coefficientNormInProof_26 o) (idealConditionCoefficientNorm_6 o) (aIdentity_92 o) (aIdentityGramCard o) (aIdentity_72 o) (subgroupSubalgebraCanonicalHeights_2 o) (aIdentityIdealIdentity o) (aIdentity_101 o) (aIdentity_106 o) (idealIdentity_71 o) (coefficientNormAIdentity_3 o) (coefficientNormAIdentity_2 o) (allDataCoefficientNorm o) (coefficientNormAIdentity o) (coefficientNormInProof_60 o) (coefficientNormInProof_43 o) (coefficientNormInProof_41 o) (subgroupSubalgebraSubringLie o) (coefficientNormInProof_30 o) (coefficientNormAIdentity_4 o) (opsCardCoefficientNorm o) (gramCard_5 o) (gramCardCoefficientNorm o) (expConditionWittVector o) (expConditionWittVector_2 o) (expCondition_16 o) (coefficientNormHselfUnfold_26 o) (coefficientNormHselfUnfold_22 o)
theorem submoduleCoefficientNorm_2 (_o : AllData) : SiegelModularVarieties.IntegralClosureBounds.PtsMatrixCondition :=
  SiegelModularVarieties.IntegralClosureBounds.submoduleInProof_66.ext
theorem injInjectiveAllData (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.LamSurjectiveCondition_2 :=
  SiegelModularVarieties.InrInlCondition.injInjective_5
theorem powerSeriesCoefficientNorm_3 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialSubgroupCondition_8 :=
  injInjectiveAllData o (allDataSubmoduleMatrix o) (coefficientNormIdealCondition_2 o) (coefficientNormIdealCondition o)
theorem powerSeriesCoefficientNorm_2 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3 :=
  SiegelModularVarieties.InrInlCondition.supportCard_2 (powerSeriesCoefficientNorm o)
theorem powerSeries_15 (o : AllData) : SiegelModularVarieties.powerSeries :=
  SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.countableConditionPowerSeries (coefficientNormInProof_29 o) (coefficientNormInProof_14 o) (coefficientNormHselfUnfold_9 o) (powerSeriesCoefficientNorm o)
theorem powerSeriesSubIff (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringMvPolynomialCondition_3 :=
  SiegelModularVarieties.InrInlCondition.mvPolynomialAeval_10 (powerSeriesCoefficientNorm_2 o) (powerSeries_15 o)
theorem subIff_17 (_o : AllData) : SiegelModularVarieties.IntegralClosureBounds.subIff :=
  SiegelModularVarieties.IntegralClosureBounds.subgroupInProof_6.p3Impl
theorem forAllDataHcoordEach_2 (_o : AllData) : SiegelModularVarieties.IntegralClosureBounds.H3Impl :=
  SiegelModularVarieties.IntegralClosureBounds.ForAllDataInProof.submoduleSubgroup
theorem forAllDataHcoordEach (_o : AllData) : SiegelModularVarieties.IntegralClosureBounds.SubsemiringDepCondition :=
  SiegelModularVarieties.IntegralClosureBounds.ForAllDataInProof.metricStrictBound
theorem hcoordEachSubIff (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_11 :=
  SiegelModularVarieties.GaloisOrbitLemmas.hcoordEach.aevalNeEval (subIff_17 o) (forAllDataHcoordEach_2 o) (forAllDataHcoordEach o)
theorem submoduleField_5 (_o : AllData) : SiegelModularVarieties.IntegralClosureBounds.submoduleField :=
  SiegelModularVarieties.IntegralClosureBounds.submoduleInProof_66.canonicalHeights_2
theorem hcoordEachIdealMembership (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_5 :=
  SiegelModularVarieties.GaloisOrbitLemmas.hcoordEach.idealMembership_2 (submoduleField_5 o)
theorem submoduleMatrixSubgroupRel (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringCharZeroCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.I.evalEqFderiv (schemeSettingCoefficientNorm o) (submoduleMatrix_39 o) (allDataSubmoduleMatrix o) (idealConditionAllData o) (allDataDenSym o) (denSymSubmoduleMatrix o) (submoduleMatrixHcoordEach o) (submoduleMatrixIdealCondition_8 o) (subgroupRel o) (submoduleCoefficientNorm_2 o) (coefficientNormIdealCondition_2 o) (coefficientNormIdealCondition o) (powerSeriesCoefficientNorm_3 o) (powerSeriesSubIff o) (relSubgroupRel o) (hcoordEachSubIff o) (hcoordEachIdealMembership o)
theorem subgroupRelSubIff (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringCharZeroCondition_4 :=
  SiegelModularVarieties.GaloisOrbitLemmas.R.isIntegralDistinct (schemeSettingCoefficientNorm o) (subgroupRel o) (forAllDataHcoordEach_2 o) (subIffSubgroup o) (subIff_39 o)
theorem idealCondition_11 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MatrixSubmoduleCondition_2 :=
  SiegelModularVarieties.InrInlCondition.castNeZeroNe_2
theorem idealCondition_14 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_23 :=
  SiegelModularVarieties.GaloisOrbitLemmas.R.hsuImpl (idealCondition_11 o)
theorem idealCondition_20 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.AnalyticOnNhdSymCondition :=
  SiegelModularVarieties.InrInlCondition.fromBlocksApply (submoduleMatrixIdealCondition_3 o)
theorem idealConditionSubmoduleMatrix_3 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringCharZeroCondition_3 :=
  SiegelModularVarieties.GaloisOrbitLemmas.PbImpl.haveIConn (idealCondition_13 o) (idealCondition_2 o) (idealCondition_20 o) (idealCondition_11 o) (submoduleCoefficientNorm_2 o)
theorem submoduleMatrixCoefficientNorm_9 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringCoreConditionCondition :=
  SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory.matrixIdentity_107 (submoduleMatrix_39 o) (coefficientNormSubmoduleMatrix_2 o) (coefficientNormInProof_14 o)
theorem idealConditionHcoordEach_3 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.AddSubgroupRowCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.PbImpl.haveINeZero (submoduleMatrixIdealCondition o) (submoduleMatrixCoefficientNorm o) (idealCondition_2 o) (idealCondition_20 o) (submoduleMatrixCoefficientNorm_9 o) (schemeSettingCoefficientNorm o)
theorem hcoordEach_5 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_8 :=
  SiegelModularVarieties.GaloisOrbitLemmas.hcoordEach.mvPolynomialEqEval
theorem coefficientNormAllData (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation :=
  SiegelModularVarieties.GaloisOrbitLemmas.I.matrixCastPos
theorem coefficientNormInProof_8 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.I.neBotComap
theorem coefficientNormIdealCondition_4 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringSpanBoundCondition :=
  SiegelModularVarieties.InrInlCondition.castNeZeroNe_8 (schemeSettingCoefficientNorm o) (coefficientNormSubmoduleMatrix_2 o)
theorem coefficientNormIdealCondition_3 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.BinaryPolynomialIsAlgClosedCondition :=
  SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory.subfieldClosure (coefficientNormIdealCondition_4 o) (allDataHcomapRange o) (coefficientNormInProof_14 o)
theorem idealConditionMvPolynomial (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringCharZeroCondition_6 :=
  SiegelModularVarieties.InrInlCondition.powBoundOneBound_2 (coefficientNormIdealCondition_4 o) (idealCondition_11 o) (idealCondition_14 o) (allDataHcomapRange o)
theorem idealConditionMvPolynomial_2 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringCharZeroCondition_5 :=
  SiegelModularVarieties.GaloisOrbitLemmas.R.pts_3 (idealCondition_11 o) (idealCondition_20 o)
theorem mvPolynomialSubmoduleMatrix_2 (o : AllData) : SiegelModularVarieties.ExpSpanBoundCondition :=
  SiegelModularVarieties.hbaseTransLe (schemeSettingCoefficientNorm o) (mvPolynomialInProof_171 o) (submoduleMatrix_39 o)
theorem idealConditionNcardCard (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringCharZeroCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.R.mvPolynomialIffHyperfilter (schemeSettingCoefficientNorm o) (idealCondition_11 o) (idealCondition_20 o) (mvPolynomialSubmoduleMatrix_2 o) (coefficientNormAllData o) (idealConditionMvPolynomial_2 o)
theorem ncardCard_3 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.LamSurjectiveCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.affineHeightLeAdd
theorem ncardCardIdealCondition (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.LamSubgroupCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.I.ncardCard (ncardCard_3 o)
theorem idealConditionCoefficientNorm (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.DisjointNcardCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.I.ncardUniv
theorem idealConditionCoefficientNorm_7 (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.ValuationSubringComapCondition :=
  SiegelModularVarieties.GaloisOrbitLemmas.I.mvPolynomialIffValuation
theorem idealConditionCoefficientNorm_9 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.PrimeOddCondition :=
  SiegelModularVarieties.hPowIdentity_8.adjoinIffSubmodule (idealCondition_11 o)
theorem coefficientNormIdealCondition_7 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringPrimeCondition_2 :=
  SiegelModularVarieties.GaloisOrbitLemmas.R.inlInrAbel (coefficientNormInProof_6 o) (schemeSettingCoefficientNorm o)
theorem idealConditionCanonicalHeights (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringCharZeroCondition_7 :=
  SiegelModularVarieties.GaloisOrbitLemmas.R.colIdentityReplace (schemeSettingCoefficientNorm o) (idealCondition_20 o) (coefficientNormAllData o) (idealConditionMvPolynomial_2 o) (submoduleMatrixCoefficientNorm_9 o) (idealConditionCoefficientNorm_9 o) (coefficientNormIdealCondition_7 o)
theorem canonicalHeights_47 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.CanonicalHeightsImpl :=
  coefficientNormHselfUnfold_17 o (coefficientNormHselfUnfold_19 o) (submoduleMatrixSubgroupRel o) (subgroupRelSubIff o) (idealCondition_14 o) (idealConditionSubmoduleMatrix_3 o) (idealConditionHcoordEach_3 o) (hcoordEach_5 o) (coefficientNormAllData o) (coefficientNormInProof_8 o) (coefficientNormIdealCondition_3 o) (idealConditionMvPolynomial o) (idealConditionMvPolynomial_2 o) (idealConditionNcardCard o) (ncardCardIdealCondition o) (idealConditionCoefficientNorm o) (submoduleMatrixCoefficientNorm_9 o) (idealConditionCoefficientNorm_7 o) (idealConditionCanonicalHeights o) (allDataSubmoduleMatrix o) (idealConditionAllData o) (submoduleMatrixAllData o)
theorem idealCondition_6 (_o : AllData) : SiegelModularVarieties.IntegralClosureBounds.CharZeroIsAlgClosedCondition_15 :=
  SiegelModularVarieties.IntegralClosureBounds.haveIIsAlgebraicField
theorem idealConditionAll_2 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringCharZeroCondition_8 :=
  SiegelModularVarieties.hPowIdentity_8.existsIntermediateFieldSubmodule (idealCondition_14 o) (coefficientNormIdealCondition_3 o) (idealCondition_6 o) (idealCondition_11 o)
theorem idealConditionAll (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubalgebraIsTranscendenceBasis :=
  SiegelModularVarieties.hPowIdentity_8.fMembershipLeftNeZeroOfMul (idealCondition_6 o)
theorem allSubgroupRel (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.FiniteDimensionalFinrankCondition_2 :=
  ((((((SiegelModularVarieties.hPowIdentity_8.all).2).2).2).2).2).1 (forAllDataHcoordEach_2 o) (subgroupRel o)
theorem allAdjoinMembership (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldIsAlgebraicCondition :=
  (((((SiegelModularVarieties.hPowIdentity_8.all).2).2).2).2).1 (allDataHcomapRange o)
theorem adjoinMembershipCanonicalHeights (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.MvPolynomialCardCondition_6 :=
  SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.adjoinMembership_2
theorem canonicalHeightsIdealCondition (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringNumberFieldCondition :=
  forAllDataStar_4 o (forAllDataStar_3 o) (forAllDataStar_2 o) (forAllDataStar o) (coefficientNormHselfUnfold_16 o) (canonicalHeights_47 o) (idealCondition_14 o) (coefficientNormIdealCondition_3 o) (idealConditionAll_2 o) (idealConditionAll o) (allSubgroupRel o) (allAdjoinMembership o) (adjoinMembershipCanonicalHeights o)
theorem coefficientNormHselfUnfold_18 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.LieSubmonoidCondition :=
  SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory.inlInrAddBound (coefficientNormInProof_6 o) (hselfUnfoldAllData o) (hselfUnfold_2 o) (hselfUnfold_3 o) (mvPolynomialInProof_62 o) (coefficientNormInProof_21 o) (subIff_48 o) (subIff_46 o) (subIff_28 o)
theorem coefficientNormIdealCondition_6 (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringLieCondition_2 :=
  SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory.algAnalyticAt (coefficientNormIdealCondition_4 o) (coefficientNormHselfUnfold_18 o) (coefficientNormInProof_21 o) (coefficientNormSubmoduleMatrix_2 o) (idealCondition_11 o)
theorem idealConditionValuationIdentity (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringLieCondition_3 :=
  SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory.valuationBoundEvalIff (coefficientNormIdealCondition_4 o) (coefficientNormHselfUnfold_18 o) (allDataHcomapRange o) (idealCondition_11 o)
theorem valuationIdentityAll (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldValuationSubringCondition :=
  SiegelModularVarieties.hPowIdentity_8.valuationIdentity_10 (allDataHcomapRange o)
theorem allHscalar (_o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldFinrankCondition_2 :=
  ((((SiegelModularVarieties.hPowIdentity_8.all).2).2).2).1
theorem hscalarInProof_3 (_o : AllData) : ThetaFunctions.hscalarImpl :=
  ThetaFunctions.hscalarInProof
theorem hscalarAllHscalar (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCardCondition_5 :=
  SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.eqOrNeMapZero (hscalarInProof_3 o)
theorem allHscalarPowerSeries (o : AllData) : SiegelModularVarieties.GaloisOrbitLemmas.SubringNumberFieldCondition_3 :=
  forAllData_8 o (canonicalHeightsIdealCondition o) (coefficientNormIdealCondition_6 o) (idealConditionValuationIdentity o) (valuationIdentityAll o) (allHscalar o) (hscalarAllHscalar o) (powerSeries_15 o) (hselfUnfold_2 o) (idealCondition_11 o)
theorem subIff_41 (o : AllData) : SiegelModularVarieties.MumfordTateBounds.AffineHeightInlIdentityCondition :=
  schemeSettingSubmoduleMatrix_4 o (schemeSettingSubmoduleMatrix_3 o) (coefficientNormInProof_7 o) (subIff_43 o) (schemeSettingValuationBound o) (valuationBound_50 o) (forAllData_3 o) (allHscalarPowerSeries o) (hscalarInProof_3 o) (mvPolynomialAllData o)
theorem subIffBoundBound (o : AllData) : SiegelModularVarieties.ToRCondition :=
  subIff_57 o (subIff_28 o) (subIff_31 o) (subIff_43 o) (subIff_76 o) (subIff_41 o)
theorem lieInProof_70 (_o : AllData) : PureShimura.Lie.MatrixCartanMatrixCondition :=
  PureShimura.LT.valuationBoundLeInduction
theorem subalgebraInProof_165 (o : AllData) : PureShimura.F.fEqFinrank :=
  PureShimura.AdelicGaloisAction.subgroupZMod_81 (subgroupZMod_21 o) (subgroupZModModel o)
theorem subgroupZMod_95 (_o : AllData) : PureShimura.AdelicGaloisAction.ModelDerivationConditionCondition :=
  PureShimura.AdelicGaloisAction.arithmeticActionSubring.normLePadicAlgCl
theorem denCoefficientNorm (o : AllData) : SymplecticEmbeddingZilberPink.FamIsAlgClosedCondition :=
  SymplecticEmbeddingZilberPink.VecDotProductVecVecEqZeroIffTheory.cardEqMinpoly (coefficientNormInProof_6 o) (hselfUnfoldAllData o) (hselfUnfold_3 o) (mvPolynomialInProof_62 o) (allDataSubmoduleMatrix_2 o)
theorem lieMatrixCondition_2 (o : AllData) : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2 :=
  SymplecticEmbeddingZilberPink.SmulOfPreconnectedSpaceTheory.gEqInl (coefficientNormInProof_6 o) (hselfUnfoldAllData o)
theorem subgroupZModDerivationCondition (o : AllData) : PureShimura.AdelicGaloisAction.DerivationCondition_3 :=
  PureShimura.AdelicGaloisAction.arithmeticActionSubring.spanIdentity_13 (coefficientNormInProof_6 o) (hselfUnfoldAllData o) (denCoefficientNorm o) (lieMatrixCondition_2 o)
theorem subgroupZMod_78 (o : AllData) : PureShimura.AdelicGaloisAction.SubringSpanBoundCondition :=
  PureShimura.AdelicGaloisAction.arithmeticActionSubring.uniformPoints_3 (coefficientNormInProof_6 o) (schemeSettingCoefficientNorm o) (coefficientNormInProof_21 o) (coefficientNormSubmoduleMatrix_2 o) (coefficientNormInProof_19 o) (canonicalHeights_7 o)
theorem subgroupZMod_87 (o : AllData) : PureShimura.AdelicGaloisAction.SubgroupSubmoduleCondition_2 :=
  PureShimura.AdelicGaloisAction.DeprecatedSepTheory.mvPolynomialInProof_113 (submoduleMatrixIdealCondition o) (lieInProof_11 o) (lieInProof_10 o) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (mvPolynomialInProof_58 o) (mvPolynomialInProof_66 o) (mvPolynomialInProof_48 o) (mvPolynomialInProof_68 o) (subringSubgroupZMod o) (mvPolynomialInProof_164 o) (mvPolynomialInProof_190 o)
theorem subgroupZMod_89 (o : AllData) : PureShimura.AdelicGaloisAction.SubgroupZModCondition_3 :=
  PureShimura.AdelicGaloisAction.DeprecatedSepTheory.mvPolynomialInProof_42 (subgroupZMod_17 o)
theorem submoduleMatrixCoefficientNorm_5 (_o : AllData) : SiegelModularVarieties.SubmoduleCondition_9 :=
  SiegelModularVarieties.fromBlocksHc
theorem submoduleMatrixCoefficientNorm_7 (_o : AllData) : SiegelModularVarieties.MatrixPosSemidefCondition :=
  SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.summableExp
theorem submoduleMatrixCoefficientNorm_2 (o : AllData) : SiegelModularVarieties.SubgroupOverCondition :=
  SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.cardFactorialMap (schemeSettingCoefficientNorm o) (submoduleMatrixCoefficientNorm_5 o) (submoduleMatrix_39 o) (submoduleMatrixCoefficientNorm_7 o)
theorem subgroupZModSubmoduleMatrix (o : AllData) : SymplecticEmbeddingZilberPink.MatrixIsHomogeneousCondition :=
  SymplecticEmbeddingZilberPink.ToCConjOfRealTheory.vEqZero (denCoefficientNorm o) (lieMatrixCondition_2 o)
theorem subgroupZMod_90 (o : AllData) : PureShimura.AdelicGaloisAction.SubgroupMemPtsCondition_2 :=
  PureShimura.AdelicGaloisAction.arithmeticActionSubring.coefficientNormReplace (submoduleMatrixCoefficientNorm_4 o) (submoduleMatrix_39 o) (submoduleMatrixCoefficientNorm_2 o) (hnormalHcAllData o) (coefficientNormInProof_14 o) (coefficientNormInProof_21 o) (coefficientNormInProof_19 o) (allDataSubmoduleMatrix o) (submoduleMatrixIdealCondition_3 o) (subgroupZModSubmoduleMatrix o) (mvPolynomialInProof_58 o) (canonicalHeights_7 o)
theorem subgroupZModSubmodule_4 (o : AllData) : PureShimura.AdelicGaloisAction.submoduleInProof_10 :=
  PureShimura.AdelicGaloisAction.DeprecatedSepTheory.psImpl (canonicalHeights_7 o) (mvPolynomialInProof_195 o) (subgroupZMod_22 o) (subgroupZMod_17 o) (subgroupZModSubmonoid o) (subgroupZModModel o) (subgroupZMod_87 o) (subgroupZMod_89 o) (subgroupZMod_90 o)
theorem subgroupZMod_73 (o : AllData) : PureShimura.CoreConditionCondition :=
  subgroupZMod_95 o (subgroupZModModel o) (subgroupZMod_21 o) (subgroupZMod_43 o) (subgroupZMod_30 o) (subgroupZModDerivationCondition o) (subgroupZMod_78 o) (subgroupZModSubmodule_4 o)
theorem subgroupZMod_80 (_o : AllData) : PureShimura.AdelicGaloisAction.ModelSubmoduleCondition_5 :=
  PureShimura.AdelicGaloisAction.ShimuraDatumOperations.traceDivisibilityY
theorem yUCondition (o : AllData) : PureShimura.YUCondition :=
  subgroupZMod_80 o (lieCanonicalHeights_2 o) (subgroupZModModel o) (subgroupZMod_21 o) (subgroupZMod_37 o) (subgroupZMod_43 o) (subgroupZMod_14 o) (subgroupZMod_42 o) (subgroupZModSubmodule_2 o) (subgroupZMod_30 o) (subgroupZMod_41 o) (subgroupZMod_50 o)
theorem subgroupZMod_60 (_o : AllData) : PureShimura.AdelicGaloisAction.HscalarModelCondition :=
  PureShimura.AdelicGaloisAction.CountGeneralPositionCondition.wittVectorCastAddHom
theorem subgroupZModSubmodule (o : AllData) : PureShimura.CoreConditionSpanInsertCondition :=
  subgroupZMod_60 o (subgroupZModHscalar o) (subgroupZModModel o) (subgroupZMod_37 o) (subgroupZMod_14 o) (subgroupZModSubmodule_2 o) (subgroupZMod_41 o)
theorem subalgebraInProof_242 (_o : AllData) : PureShimura.SpecialPointFrobenius.RootSetAevalCondition :=
  PureShimura.SpecialPointFrobenius.overSpecNumberField
theorem theor (o : AllData) : DedekindZetaIsArithFrobAtTheory_2.NumberFieldDifferentiableOnCondition :=
  o.topInProof_47
theorem theorTop (o : AllData) : DedekindZetaIsArithFrobAtTheory_2.EqvSymCondition :=
  o.topInProof_42
theorem theorTheorTop (o : AllData) : DedekindZetaIsArithFrobAtTheory_2.KeepCondition :=
  ⟨(theor o), (theorTop o)⟩
theorem topLie_6 (o : AllData) : PureShimura.E.EqvSymCondition :=
  GivenLeafTheory.subMemSubmodule (theorTheorTop o)
theorem topLie_5 (_o : AllData) : PureShimura.ToMonoidHomUnderTheory.ValuationSubringComapCondition :=
  PureShimura.ToMonoidHomUnderTheory.mvPolynomialIffValuation
theorem subalgebraInProof_89 (o : AllData) : PureShimura.SpecialPointFrobenius.FiniteDimensionalSubmoduleMatrix :=
  subalgebraInProof_242 o (topLie_6 o) (topLie_5 o)
theorem subalgebraInProof_62 (_o : AllData) : PureShimura.SpecialPointFrobenius.PolynomialNatDegreeCondition :=
  PureShimura.SpecialPointFrobenius.haveIIsEmpty
theorem subalgebraInProof_55 (_o : AllData) : PureShimura.SpecialPointFrobenius.DetMatrixCondition_2 :=
  PureShimura.SpecialPointFrobenius.hfxAlgebraMap
theorem subalgebraInProof_94 (_o : AllData) : PureShimura.SpecialPointFrobenius.MvPolynomialEvalCondition_4 :=
  PureShimura.SpecialPointFrobenius.huExpSym
theorem lieSubringLie_2 (o : AllData) : PureShimura.GaloisActionOnPoints.AnalyticAtIsLinearMapCondition :=
  PureShimura.GaloisActionOnPoints.Ab.evalDistinct_7 (lieInProof_11 o) (lieInProof_10 o) (subringLie o)
theorem submoduleMatrixLie (o : AllData) : PureShimura.GaloisActionOnPoints.IdealCondition_2 :=
  (PureShimura.GaloisActionOnPoints.powIdentitySubringCondition (allDataHcomapRange o) (powerSeriesCoefficientNorm o) (submoduleMatrixCoefficientNorm o) (submoduleMatrix_34 o) (mvPolynomialHcMin_2 o) (mvPolynomialHcMin o) (hcMinCoefficientNorm o) (lieInProof_11 o) (lieInProof_10 o) (lieTheor o) (lieLieTheor_3 o) (lieTheorSubring_2 o) (canonicalHeights_7 o) (lieLieTheor o) (lieCanonicalHeights_2 o) (lieHcMin_3 o) (canonicalHeightsSubgroupZMod o) (canonicalHeightsMvPolynomial o) (subringInProof_46 o) (subringInProof_52 o) (subringInProof_114 o) (subringInProof_106 o) (subringLie o) (lieSubringLie o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_68 o) (mvPolynomialInProof_164 o) (lieTheorSubring o) (subringSubgroupZMod o) (uniformBoundsSubringLie o) (submoduleMatrixCanonicalHeights o)).2
theorem canonSubgroupSubalgebra (o : AllData) : PureShimura.GaloisActionOnPoints.RCondition :=
  PureShimura.GaloisActionOnPoints.IsPreconnectedConnectedComponentInTheory.canonInProof (lieSubringLie_2 o) (submoduleMatrixLie o)
theorem subgroupSubalgebraSubring (o : AllData) : GivenLeafTheory.MatrixSubmoduleCondition_2 :=
  GivenLeafTheory.linearIndependentEqInl (canonSubgroupSubalgebra o)
theorem subalgebraInProof_107 (o : AllData) : PureShimura.SpecialPointFrobenius.SubMembershipValuationCondition :=
  Nonempty.elim (subgroupSubalgebraSubring o) fun S => PureShimura.SpecialPointFrobenius.algebIdentity (S := S) (subgroupZModSubgroup o) (lieHcMin_3 o)
theorem subalgebraInProof_243 (_o : AllData) : PureShimura.SpecialPointFrobenius.SubringConditionCondition_2 :=
  PureShimura.SpecialPointFrobenius.intermediateFieldAdjoin_23
theorem idealSpan_20 (_o : AllData) : PureShimura.PadicFrobenius.CoprimeSubalgebraConditionCondition :=
  PureShimura.PadicFrobenius.EqLiftRingHomFactorPowTheory.valuationEqMinpoly
theorem idealSpanIdealIdentity (_o : AllData) : PureShimura.PadicFrobenius.SubringCountableCondition :=
  PureShimura.PadicFrobenius.locSubalgebra
theorem idealSpanIdealIdentity_2 (_o : AllData) : PureShimura.PadicFrobenius.PointsUniformCondition :=
  PureShimura.FrobeniusLifts.idealSpan_4
theorem idealIdentitySubmodule_2 (_o : AllData) : PureShimura.PadicFrobenius.MatrixConditionMatrixCondition :=
  PureShimura.FrobeniusLifts.contDiffAtEqFderiv_2
theorem idealIdentitySubmodule (_o : AllData) : PureShimura.PadicFrobenius.ValuationConditionInlCondition :=
  PureShimura.FrobeniusLifts.idealIdentity
theorem submoduleSubfieldNat (o : AllData) : PureShimura.PadicFrobenius.MatrixLiftCondition_2 :=
  PureShimura.PadicFrobenius.submoduleInProof_18.subfieldNat (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o)
theorem starIdentitySubalgebra (_o : AllData) : PureShimura.PadicFrobenius.MvPolynomialSubringCondition_2 :=
  PureShimura.FrobeniusLifts.starIdentity_3
theorem subalgebraInProof_92 (o : AllData) : PureShimura.SpecialPointFrobenius.CanonicalHeightsSubgroupZMod :=
  PureShimura.SpecialPointFrobenius.traceEqSum (idealSpan_20 o) (idealSpanIdealIdentity o) (canonicalHeights_7 o) (canonicalHeightsSubgroupZMod o) (subgroupZModModel o) (subalgebraInProof_55 o) (submoduleSubfieldNat o) (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (starIdentitySubalgebra o) (idealIdentitySubmodule o)
theorem subringLieTheor (o : AllData) : PureShimura.H.SubMembershipArithmeticAction_2 :=
  PureShimura.AutomorphicForms.G.redMemPts (lieTheorSubring o) (subringInProof_128 o)
theorem forAllDataSubring_2 (o : AllData) : PureShimura.H.TotalDegreeIdealCondition :=
  PureShimura.Z.ForAllDataInProof.mvPolynomialEqZero (subringInProof_46 o) (subringLie o) (subringInProof_87 o) (subringLieTheor o)
theorem subringInProof_280 (_o : AllData) : PureShimura.Z.IsDomainIsIntegrallyClosedCondition :=
  PureShimura.Z.subringInProof.conclusionInProof
theorem subringInProof_196 (o : AllData) : PureShimura.MBImpl.IsDomainIsIntegrallyClosedCondition :=
  GivenLeafTheory.conclusionInProof (subringInProof_280 o)
theorem subringInProof_100 (_o : AllData) : PureShimura.Z.IdealMvPolynomialCondition_7 :=
  PureShimura.Z.A.conclusionInProof_2
theorem subringFullCondition (o : AllData) : PureShimura.MBImpl.IdealMvPolynomialCondition_7 :=
  GivenLeafTheory.conclusionInProof_2 (subringInProof_100 o)
theorem submoduleInProof_347 (o : AllData) : PureShimura.HeckeWronskians.MeasurableConditionSubsemiringDep :=
  PureShimura.HeckeWronskians.P.subInProof_6 (powerSeriesCoefficientNorm o) (lieInProof_11 o) (lieInProof_10 o) (subringInProof_46 o) (canonicalHeights_7 o) (lieLieTheor o) (lieSubring o) (subgroupZMod_24 o) (subgroupZMod_33 o) (subgroupZMod_20 o)
theorem submoduleLie (o : AllData) : PureShimura.H.PtsTailGtCondition :=
  PureShimura.HeckeWronskians.P.idealEqLog (lieInProof_11 o) (lieInProof_10 o) (subringInProof_46 o) (subringLie o) (subgroupZMod_24 o) (subgroupZModSubmodule_2 o) (subgroupZModYPairCondition o) (submoduleInProof_347 o)
theorem subgroupZMod_61 (_o : AllData) : PureShimura.AdelicGaloisAction.SubmoduleSubmoduleSubmoduleCondition :=
  PureShimura.AdelicGaloisAction.hMulEqZero_9.expIdentityLieSub
theorem subgroupZModAllData (_o : AllData) : PureShimura.GaloisActionOnPoints.MvPolynomialSubgroupCondition_10 :=
  PureShimura.GaloisActionOnPoints.MemIInfFiniteTendstoIInfTheory.isOpenMemTarget
theorem subgroupZMod_29 (o : AllData) : PureShimura.GaloisActionOnPoints.IsAlgebraicSubringCondition_2 :=
  PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.epImpl (subgroupZModAllData o)
theorem subgroupZModEvalIff_2 (_o : AllData) : PureShimura.GaloisActionOnPoints.OfRealCondition :=
  PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.epsilonMulVecMulVec
theorem subgroupZMod_32 (o : AllData) : PureShimura.AdelicGaloisAction.ExpSymSubgroupCondition :=
  PureShimura.AdelicGaloisAction.CastAddHomCompLeftTheory.evalIff_19 (subgroupZModHscalar o) (subgroupZModModel o) (subgroupZMod_37 o) (subgroupZModSubmodule_2 o) (subgroupZMod_41 o) (lieHcMin_3 o)
theorem canonicalHeightsSubring (o : AllData) : PureShimura.GaloisActionOnPoints.IsAlgebraicSubDepCondition :=
  PureShimura.GaloisActionOnPoints.CosAddSinAddTheory.torMulIdentity (powerSeriesCoefficientNorm o) (canonicalHeights_7 o) (lieCanonicalHeights_2 o) (lieHcMin_3 o) (canonicalHeightsSubgroupZMod o)
theorem subalgebraInProof_63 (_o : AllData) : PureShimura.ChevalleyGroups.ForAllDataIsLocalRingCondition_2 :=
  PureShimura.ChevalleyGroups.toOverFromSpecStalk
theorem subalgebraInProof_61 (_o : AllData) : PureShimura.ChevalleyGroups.MvPolynomialCardCondition :=
  PureShimura.ChevalleyGroups.genSubmodule
theorem subalgebraInProof_104 (_o : AllData) : PureShimura.ChevalleyGroups.NumberFieldFinrankCondition_2 :=
  PureShimura.ChevalleyGroups.containsSpecialLinear_3
theorem subalgebraInProof_91 (_o : AllData) : PureShimura.ChevalleyGroups.ForAllDataSubringCondition :=
  PureShimura.ChevalleyGroups.Decompositions.unitRangeFilter
theorem subalgebraInProof_80 (_o : AllData) : PureShimura.ChevalleyGroups.SubfieldCountableCondition :=
  PureShimura.ChevalleyGroups.comapIdentityConnectedComponentIn
theorem subalgebraInProof_82 (_o : AllData) : PureShimura.ChevalleyGroups.IdealValuationSubringCondition :=
  PureShimura.ChevalleyGroups.submoduleMatrixSubalgebra
theorem subringLieLieTheor (o : AllData) : PureShimura.GaloisActionOnPoints.DifferentiableAnalyticOnNhdCondition :=
  PureShimura.GaloisActionOnPoints.Ab.vanishingIdealEqIdeal_2 (subringLie o) (lieSubringLie o)
theorem lieTheorSubring_4 (o : AllData) : PureShimura.GaloisActionOnPoints.ModelHeightCondition :=
  PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory.mvPolynomialEqEval_2 (lieLieTheor_3 o) (lieTheor o) (lieSubringLie o)
theorem lieTheorSubring_5 (o : AllData) : PureShimura.GaloisActionOnPoints.ToRCondition :=
  PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory.ofRealIdentity (lieLieTheor_3 o) (lieTheor o) (lieTheorSubring_2 o)
theorem matrixInProof_523 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.matrixInProof_3.ContainsSpecialLinearIntermediate S :=
  PureShimura.IsLeastCondition.subfieldIffThreePos (S := S) (powerSeriesCoefficientNorm o) (lieHcMin_3 o) (canonicalHeightsSubgroupZMod o) (lieInProof_11 o) (lieInProof_10 o) (subringInProof_46 o) (subringLie o) (lieSubringLie o) (lieLieTheor o) (lieHcMin o) (subgroupZMod_19 o) (lieSubring o) (subgroupZMod_24 o) (subgroupZMod_33 o) (subringInProof_52 o) (subringSubringSubmodule o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_68 o) (subgroupZModSubmodule_2 o) (subgroupZModYPairCondition o) (mvPolynomialInProof_48 o) (yUCondition o) (subgroupZModSubmodule o) (subgroupZMod_14 o) (forAllDataSubring_2 o) (subringInProof_196 o) (submoduleMatrixCoefficientNorm o) (binaryPolynomialSubmoduleMatrix o) (subringFullCondition o) (canonicalHeights_7 o) (lieTheor o) (subgroupZModModel o) (allDataHcomapRange o) (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (mvPolynomialInProof_66 o) (mvPolynomialCanonicalHeights o) (uniformBoundsSubringLie o) (submoduleMatrixCanonicalHeights o) (subgroupZModSubgroup o) (subgroupZModSubgroup_2 o) (submoduleLie o) (subgroupZMod_22 o) (subgroupZMod_30 o) (subgroupZMod_48 o) (subgroupZMod_61 o) (subgroupZMod_42 o) (subgroupZMod_31 o) (subgroupZMod_29 o) (subgroupZModEvalIff_2 o) (subgroupZMod_32 o) (subgroupZModHscalar o) (subringSubgroupZMod o) (canonicalHeightsMvPolynomial o) (lieLieTheor_3 o) (lieTheorSubring_2 o) (subgroupZMod_17 o) (subgroupZModTypCondition o) (subgroupZMod_34 o) (lieSubringLie_2 o) (canonicalHeightsSubring o) (subalgebraInProof_63 o) (subalgebraInProof_61 o) (subalgebraInProof_104 o) (subalgebraInProof_91 o) (subalgebraInProof_80 o) (subalgebraInProof_82 o) (subringLieLieTheor o) (lieTheorSubring_4 o) (lieTheorSubring_5 o) (subringSubmodule o) (subalgebraInProof_62 o) (subalgebraInProof_55 o)
theorem matrixInProof_603 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.matrixInProof_3.PrimeValuationSubringCondition_2 S :=
  PureShimura.IsLeastCondition.matrixInProof_639 (S := S) (powerSeriesCoefficientNorm o) (lieHcMin_3 o) (canonicalHeightsSubgroupZMod o) (lieInProof_11 o) (lieInProof_10 o) (subringInProof_46 o) (subringLie o) (lieSubringLie o) (lieLieTheor o) (lieHcMin o) (subgroupZMod_19 o) (lieSubring o) (subgroupZMod_24 o) (subgroupZMod_33 o) (subringInProof_52 o) (subringSubringSubmodule o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_68 o) (subgroupZModSubmodule_2 o) (subgroupZModYPairCondition o) (mvPolynomialInProof_48 o) (yUCondition o) (subgroupZModSubmodule o) (subgroupZMod_14 o) (forAllDataSubring_2 o) (subringInProof_196 o) (submoduleMatrixCoefficientNorm o) (binaryPolynomialSubmoduleMatrix o) (subringFullCondition o)
theorem matrixInProof_627 (o : AllData) : PureShimura.matrixInProof_3.NumberFieldFinrankCondition_2 :=
  PureShimura.matrixInProof_3.TopAdjoinIUnionTheory.factorialBound (powerSeriesCoefficientNorm o)
theorem matrixInProof_401 (_o : AllData) : PureShimura.PadicFrobenius.AlgebraicNumbersIsAlgebraicCondition :=
  PureShimura.PadicFrobenius.M.derivationEqTop
theorem matrixElim_8 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PadicFrobenius.TopSubgroupCondition S :=
  PureShimura.PadicFrobenius.selAddBound (S := S) (matrixInProof_523 o S) (matrixInProof_603 o S) (matrixInProof_627 o) (idealSpanIdealIdentity o) (matrixInProof_401 o)
theorem subalgebraInProof_124 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialPointFrobenius.BasisIntermediateFieldCondition S :=
  subalgebraInProof_243 o (subgroupZModSubmodule o) (subalgebraInProof_62 o) (subalgebraInProof_55 o) (subalgebraInProof_107 o) (subalgebraInProof_92 o) S (matrixElim_8 o S)
theorem fullCondition_9 (_o : AllData) : PureShimura.GaloisRepresentations.NumberFieldMvPolynomialCondition_2 :=
  PureShimura.GaloisRepresentations.fullCondition_3
theorem fullCondition_13 (o : AllData) : PureShimura.GaloisRepresentations.PrimeMatrixCondition_6 :=
  PureShimura.GaloisRepresentations.ringHomMapMatrix (fullCondition_9 o)
theorem fullCondition_20 (_o : AllData) : PureShimura.SpecialClosureComplexity.MvPolynomialCharZeroCondition :=
  PureShimura.SpecialClosureComplexity.expAevalIdentity.mvPolynomialXCharpoly
theorem fullCondition_18 (o : AllData) : PureShimura.GaloisRepresentations.SubmoduleFiniteDimensionalCondition :=
  PureShimura.GaloisRepresentations.powBoundNumberField (topLie_6 o) (topLie_5 o) (valuationBound_50 o) (forAllData_3 o)
theorem fullCondition_17 (_o : AllData) : PureShimura.GaloisRepresentations.NumberFieldMatrixCondition :=
  PureShimura.GaloisRepresentations.fullCondition_4
theorem fullCondition_23 (_o : AllData) : PureShimura.GaloisRepresentations.MatrixPrimeCondition :=
  PureShimura.GaloisRepresentations.primeOut_13
theorem fullCondition_19 (_o : AllData) : PureShimura.SpecialClosureComplexity.EncArrCondition :=
  PureShimura.SpecialClosureComplexity.haveICharZeroOfInjectiveAlgebraMap
theorem fullCondition_14 (_o : AllData) : PureShimura.GaloisRepresentations.CenLieCondition :=
  PureShimura.GaloisRepresentations.mulIdentityLieIdeal
theorem fullCondition_11 (o : AllData) : PureShimura.GaloisRepresentations.MatrixIsIntegralCondition :=
  PureShimura.GaloisRepresentations.B1Impl.powMemIdeal (fullCondition_14 o)
theorem fullCondition_12 (_o : AllData) : PureShimura.GaloisRepresentations.SubalgebraPrimeCondition_3 :=
  PureShimura.GaloisRepresentations.matrixLim
theorem lieInProof_52 (_o : AllData) : PureShimura.Lie.SubringCharZeroCondition :=
  PureShimura.LT.M.elimRep
theorem lieInProof_48 (_o : AllData) : PureShimura.Lie.CharZeroCardCondition :=
  PureShimura.LT.M.isAddTorsionFreeOfIsTorsionFree
theorem lieInProof_104 (_o : AllData) : PureShimura.Lie.RangeBoundLieSubalgebraCondition :=
  PureShimura.LT.R.redXIdentity
theorem lieInProof_122 (o : AllData) : PureShimura.Lie.IsDomainHenselianLocalRingCondition :=
  PureShimura.LT.isAlgClosedIsLocalRing (submoduleMatrix_44 o)
theorem lieTop (o : AllData) : PureShimura.E.SubalgebraEndCondition_2 :=
  PureShimura.LT.mulEqPow_2 (lieMatrixCondition o) (lieInProof_48 o)
theorem topCoefficientNorm_2 (_o : AllData) : PureShimura.E.IsAlgClosedCondition_2 :=
  PureShimura.E.TraceCompCommExtIffMulVecTheory.cardGtPts
theorem topCoefficientNorm_3 (o : AllData) : PureShimura.InvariantKernel.PtsFullCondition :=
  PureShimura.MinusculeWeights.moveInProof_6 (powerSeriesCoefficientNorm o)
theorem topCoefficientNorm_4 (o : AllData) : PureShimura.SpecialClosureComplexity.MatrixSubmoduleCondition_3 :=
  PureShimura.Top.U.pderivGtMatrix (coefficientNormInProof_6 o) (lieMatrixCondition_2 o) (lieInProof_11 o) (liePtsCondition o) (lieInProof_52 o) (lieMatrixCondition o) (topInProof_50 o) (topInProof_51 o) (lieInProof_27 o) (topCoefficientNorm_3 o)
theorem topTop_3 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.E.SubalgebraFinrankCondition_2 S :=
  PureShimura.Top.MulVecNegTopTheory.hmapImpl (S := S) (topInProof_34 o) (lieHcMin_3 o) (subgroupZMod_22 o) (subgroupZMod_17 o) (subgroupZModTypCondition o) (subgroupZMod_14 o) (subgroupZMod_48 o)
theorem topSubgroupZMod (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.E.MinimalValuationPrimesCondition S :=
  PureShimura.Top.MulVecNegTopTheory.injAddBound (S := S) (powerSeriesCoefficientNorm o) (subgroupZModHscalar o) (lieLieTheor o) (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (subgroupZMod_14 o) (subgroupZModModel o) (subgroupZMod_21 o) (subgroupZMod_43 o) (subgroupZMod_31 o) (subgroupZModSubmodule_2 o) (subgroupZModTypCondition o) (subgroupZMod_30 o) (subgroupZMod_23 o)
theorem envRecSubalgebra_3 (_o : AllData) : PureShimura.MulFinTwoEtaFinTwoTheory.TopPrimeCondition :=
  PureShimura.NumberFieldLamCondition.addBoundFactorialBound
theorem envRecSubalgebra (_o : AllData) : PureShimura.PadicFrobenius.CoreSubgroupConditionCondition :=
  PureShimura.PadicFrobenius.envRec_3
theorem subalgebraInProof_236 (_o : AllData) : PureShimura.SpecialPointFrobenius.MatrixSubgroupZModCondition :=
  PureShimura.SpecialPointFrobenius.sepFin
theorem subalgebraInProof_222 (_o : AllData) : PureShimura.SpecialPointFrobenius.FiniteDimensionalSubmoduleMatrix_2 :=
  PureShimura.SpecialPointFrobenius.matrixInlInr
theorem subalgebraInProof_147 (_o : AllData) : PureShimura.SpecialPointFrobenius.ElimMatrixCondition :=
  PureShimura.SpecialPointFrobenius.univGtPow
theorem subalgebraInProof_177 (_o : AllData) : PureShimura.SpecialPointFrobenius.MinpolySeparableCondition_2 :=
  PureShimura.SpecialPointFrobenius.vIdentityOneLtPow
theorem subalgebraInProof_182 (_o : AllData) : PureShimura.SpecialPointFrobenius.BinaryPolynomialIsAlgClosedCondition :=
  PureShimura.SpecialPointFrobenius.natDegreeLeN_2
theorem subalgebraInProof_237 (o : AllData) : PureShimura.SpecialPointFrobenius.FiniteDimensionalSubmoduleMatrix_3 :=
  subalgebraInProof_177 o (subalgebraInProof_182 o)
theorem subalgebraInProof_140 (o : AllData) : PureShimura.SpecialPointFrobenius.MinpolySeparableCondition :=
  subalgebraInProof_222 o (subalgebraInProof_147 o) (subalgebraInProof_237 o)
theorem subalgebraSubgroupZMod_2 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PadicFrobenius.MeasurableSpaceMeasureCondition_2 S :=
  subalgebraInProof_236 o (subgroupZModModel o) (subgroupZMod_23 o) (subgroupZModSubmodule o) (subalgebraInProof_62 o) (subalgebraInProof_55 o) (subalgebraInProof_94 o) (subalgebraInProof_107 o) (subalgebraInProof_140 o) S (subalgebraInProof_124 o S)
theorem subalgebraInProof_180 (_o : AllData) : PureShimura.SpecialPointFrobenius.SubalgebraCondition_11 :=
  PureShimura.SpecialPointFrobenius.primesGam
theorem subalgebraInProof_244 (_o : AllData) : PureShimura.SpecialPointFrobenius.PrimeFiniteDimensionalCondition :=
  PureShimura.SpecialPointFrobenius.SubgroupMatRangeMatData.powIdentityFactorial
theorem subalgebraInProof_121 (_o : AllData) : PureShimura.SpecialPointFrobenius.MeasurableConditionSubsemiringDep :=
  PureShimura.SpecialPointFrobenius.SubgroupMatRangeMatData.subInProof_6
theorem subalgebraInProof_246 (o : AllData) : PureShimura.SpecialPointFrobenius.MinpolySeparableCondition_4 :=
  subalgebraInProof_244 o (subalgebraInProof_89 o) (subalgebraInProof_147 o) (subalgebraInProof_121 o)
theorem subalgebraInProof_268 (_o : AllData) : PureShimura.SpecialPointFrobenius.DistBoundSubmoduleCondition :=
  PureShimura.SpecialPointFrobenius.SubgroupMatRangeMatData.mulEqIsOfFinOrder
theorem subalgebraInProof_250 (o : AllData) : PureShimura.PadicFrobenius.PolynomialDifferentiableCondition :=
  subalgebraInProof_180 o (subalgebraInProof_55 o) (subalgebraInProof_246 o) (subalgebraInProof_268 o)
theorem pairConditionAllData (_o : AllData) : PureShimura.PadicFrobenius.PrimeLiftCondition :=
  PureShimura.PadicFrobenius.MvPowerSeriesSliceCondition.finrankIdentityNeZero
theorem pairCondition_11 (o : AllData) : PureShimura.PadicFrobenius.DerivationConditionMvPowerSeries :=
  PureShimura.PadicFrobenius.FrobeniusMatrices.bothIdealIdentity (idealSpanIdealIdentity_2 o) (starIdentitySubalgebra o) (idealIdentitySubmodule o) (pairConditionAllData o)
theorem pairCondition_12 (o : AllData) : PureShimura.PadicFrobenius.DerivationConditionMCondition :=
  PureShimura.PadicFrobenius.MvPowerSeriesSliceCondition.matrixMulVec (starIdentitySubalgebra o)
theorem pairCondition_8 (o : AllData) : PureShimura.PadicFrobenius.PairCondition_5 :=
  PureShimura.PadicFrobenius.FrobeniusMatrices.mulEqSum (pairConditionAllData o)
theorem normIdentityAllData (_o : AllData) : PureShimura.PadicFrobenius.AddSubmonoidProjCondition :=
  PureShimura.PadicFrobenius.R2Impl.tendstoGtCompletion
theorem normIdentity_77 (o : AllData) : PureShimura.PadicFrobenius.MatrixConditionMonotoneCondition_2 :=
  PureShimura.PadicFrobenius.R2Impl.mulMemLinearMap (pairConditionAllData o) (normIdentityAllData o) (idealSpanIdealIdentity o)
theorem normIdentity_106 (o : AllData) : PureShimura.PadicFrobenius.MatrixConditionMonotoneCondition :=
  PureShimura.PadicFrobenius.R2Impl.twoPosMono (pairConditionAllData o) (idealSpanIdealIdentity o)
theorem normIdentity_87 (o : AllData) : PureShimura.PadicFrobenius.MatrixConditionIsAlgebraicCondition :=
  PureShimura.PadicFrobenius.R2Impl.normIdentity_9 (idealSpanIdealIdentity o)
theorem normIdentitySubalgebra_2 (o : AllData) : PureShimura.PadicFrobenius.PtsMatrixCondition :=
  PureShimura.PadicFrobenius.R2Impl.ext (pairConditionAllData o) (idealSpanIdealIdentity o)
theorem normIdentitySubalgebra (o : AllData) : PureShimura.PadicFrobenius.MatrixConditionSubringCondition_2 :=
  PureShimura.PadicFrobenius.FrobeniusMatrices.normEqExp_4 (idealSpanIdealIdentity_2 o) (starIdentitySubalgebra o) (idealIdentitySubmodule o) (pairConditionAllData o) (normIdentity_106 o) (normIdentity_87 o) (normIdentitySubalgebra_2 o)
theorem subalgebraInProof_117 (_o : AllData) : PureShimura.ChevalleyGroups.MorGtSubringCondition :=
  PureShimura.ChevalleyGroups.Jm.detCastDet_2
theorem subalgebraCanonicalHeights_2 (_o : AllData) : PureShimura.PadicFrobenius.SubLieCondition :=
  PureShimura.PadicFrobenius.ExistsMaximalForSubEqSelfTheory.arithmeticActionIdentity_3
theorem subalgebraCanonicalHeights_3 (_o : AllData) : PureShimura.PadicFrobenius.PrimeSubmonoidCondition :=
  PureShimura.PadicFrobenius.B.topEquivFin
theorem subalgebraCanonicalHeights (o : AllData) : PureShimura.PadicFrobenius.IntegralBoundCenCondition :=
  subalgebraCanonicalHeights_3 o (subalgebraInProof_61 o) (subalgebraInProof_80 o)
theorem canonicalHeights_46 (o : AllData) : PureShimura.GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition :=
  PureShimura.GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.valuationLePow (subringSubgroupZMod o) (uniformBoundsSubringLie o) (submoduleMatrixCanonicalHeights o) (canonicalHeightsMvPolynomial o) (lieCanonicalHeights_2 o)
theorem derivationCondition_4 (o : AllData) : PureShimura.E.DerivationCondition :=
  PureShimura.E.IsRegularIsAdicCompleteCondition.derivationCondition_2 (canonicalHeights_46 o) (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o)
theorem subalgebraInProof_135 (_o : AllData) : PureShimura.ChevalleyGroups.ForAllDataValuationSubringCondition_2 :=
  PureShimura.ChevalleyGroups.Decompositions.intBaseElim
theorem subalgebraDerivationCondition_2 (o : AllData) : PureShimura.PadicFrobenius.B.MemOfEqOfMemCondition :=
  PureShimura.PadicFrobenius.B.factorialBoundRel (subalgebraInProof_61 o) (subalgebraInProof_80 o) (subalgebraInProof_135 o) (derivationCondition_4 o) (matrixInProof_401 o)
theorem mulMembershipSubalgebra (o : AllData) : PureShimura.PadicFrobenius.AddSubgroupMatrixCondition :=
  PureShimura.PadicFrobenius.B.mulMembership (subalgebraInProof_117 o) (subalgebraCanonicalHeights_2 o) (subalgebraCanonicalHeights o) (matrixInProof_401 o) (derivationCondition_4 o) (subalgebraDerivationCondition_2 o)
theorem injectiveCondition_4 (_o : AllData) : PureShimura.PadicFrobenius.InjectiveCondition :=
  PureShimura.PadicFrobenius.X.atTopMemSubMembership
theorem subalgebraInProof_211 (o : AllData) : PureShimura.SpecialPointFrobenius.IsUnitMatrixCondition :=
  PureShimura.SpecialPointFrobenius.sumIdentity_59 (idealSpan_20 o) (idealSpanIdealIdentity o)
theorem subalgebraInProof_137 (_o : AllData) : PureShimura.ChevalleyGroups.IsAlgClosedLamCondition :=
  PureShimura.ChevalleyGroups.Decompositions.existsLeNatAbs_2
theorem subalgebraInProof_158 (_o : AllData) : PureShimura.ChevalleyGroups.IsOfFinAddOrderLinearIndependent :=
  PureShimura.ChevalleyGroups.topCastZero
theorem etaleLam_2 (o : AllData) : PureShimura.PadicEtaleCharts.SplitTorusWeights.IsAlgebraicLocCondition :=
  PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory.impIsPrime (idealSpanIdealIdentity o)
theorem etaleLamLogBound_2 (o : AllData) : PureShimura.PadicEtaleCharts.SplitTorusWeights.SubmoduleCardCondition_2 :=
  PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory.degreeEqPow (powerSeriesCoefficientNorm o) (etaleLam_2 o)
theorem etaleLamLogBound (o : AllData) : PureShimura.PadicEtaleCharts.ElimInrBindCondition :=
  PureShimura.PadicEtaleCharts.SplitTorusWeights.etaleLam (idealSpanIdealIdentity o) (etaleLam_2 o) (etaleLamLogBound_2 o)
theorem logBound_437 (o : AllData) : PureShimura.PadicEtaleCharts.logBound_19 :=
  PureShimura.PadicEtaleCharts.SplitTorusWeights.logBound_252 (idealSpanIdealIdentity o)
theorem topPairCondition_2 (o : AllData) : PureShimura.PadicFrobenius.RangeAlgebraMapCondition :=
  (PureShimura.PadicEtaleCharts.top (idealSpanIdealIdentity o) (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (pairCondition_11 o) (pairCondition_12 o) (pairConditionAllData o) (pairCondition_8 o) (normIdentity_77 o) (normIdentitySubalgebra o) (submoduleSubfieldNat o) (mulMembershipSubalgebra o) (injectiveCondition_4 o) (matrixInProof_401 o) (subalgebraCanonicalHeights_2 o) (subalgebraCanonicalHeights o) (subalgebraInProof_211 o) (subalgebraInProof_61 o) (subalgebraInProof_80 o) (subalgebraInProof_63 o) (subalgebraInProof_137 o) (subalgebraInProof_158 o) (subalgebraInProof_117 o) (powerSeriesCoefficientNorm o) (etaleLamLogBound o) (logBound_437 o)).1
theorem subalgebraInProof_151 (o : AllData) : PureShimura.ChevalleyGroups.LieSubmonoidCondition :=
  PureShimura.ChevalleyGroups.Decompositions.inlInrAddBound (subalgebraInProof_104 o)
theorem subalgebraInProof_153 (_o : AllData) : PureShimura.ToMonoidHomUnderTheory.DifferentiableAnalyticAtCondition :=
  PureShimura.ChevalleyGroups.submoduleMatrixSubalgebra_3
theorem subalgebraSubalgebraRed (_o : AllData) : PureShimura.ToMonoidHomUnderTheory.SubalgebraForAllDataCondition :=
  PureShimura.ChevalleyGroups.submoduleMatrixSubalgebra_4
theorem subalgebraSubalgebraRed_2 (o : AllData) : PureShimura.PadicFrobenius.UltrafilterDerivationCondition_2 :=
  PureShimura.PadicFrobenius.hInlGt.constantCoeffEqAlgebraMap (idealSpanIdealIdentity o) (subalgebraInProof_135 o) (subalgebraInProof_151 o) (subalgebraInProof_153 o) (subalgebraSubalgebraRed o)
theorem subalgebraRedSubalgebra (o : AllData) : PureShimura.PadicFrobenius.A.MatrixExistsSingleCondition :=
  PureShimura.PadicFrobenius.B.subalgebraRed (subalgebraInProof_117 o) (subalgebraCanonicalHeights_2 o) (subalgebraCanonicalHeights o)
theorem polynomialIdentityIdealSpan (o : AllData) : PureShimura.PadicFrobenius.SubmoduleIsHomogeneousCondition :=
  PureShimura.PadicFrobenius.A.polynomialIdentity (mulMembershipSubalgebra o) (subalgebraRedSubalgebra o) (idealSpanIdealIdentity o) (idealSpan_20 o) (submoduleSubfieldNat o) (starIdentitySubalgebra o) (subalgebraInProof_135 o)
theorem submoduleSubalgebra_8 (o : AllData) : PureShimura.PadicFrobenius.SubringFinrankIdentityCondition :=
  PureShimura.PadicFrobenius.submoduleInProof_18.natIdealIdentity (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (subalgebraInProof_80 o) (idealSpanIdealIdentity o) (polynomialIdentityIdealSpan o)
theorem selGrpYUCondition (o : AllData) : PureShimura.PadicFrobenius.RelativeInequalityAtSubringCondition :=
  PureShimura.PadicFrobenius.A.selGrp (mulMembershipSubalgebra o) (yUCondition o)
theorem submoduleSubalgebraTop (_o : AllData) : PureShimura.PadicFrobenius.SubalgebraForAllDataCondition_3 :=
  PureShimura.PadicFrobenius.hInlGt.leRflUnit
theorem submoduleSubalgebraTop_2 (o : AllData) : PureShimura.PadicFrobenius.MatMatrixCondition :=
  PureShimura.PadicFrobenius.X.finrankBoundSubfieldMap (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (idealSpanIdealIdentity o) (submoduleSubalgebraTop o) (polynomialIdentityIdealSpan o) (submoduleSubalgebra_8 o)
theorem topPairCondition (o : AllData) : PureShimura.PadicFrobenius.MatrixOverCondition_2 :=
  (PureShimura.PadicEtaleCharts.top (idealSpanIdealIdentity o) (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (pairCondition_11 o) (pairCondition_12 o) (pairConditionAllData o) (pairCondition_8 o) (normIdentity_77 o) (normIdentitySubalgebra o) (submoduleSubfieldNat o) (mulMembershipSubalgebra o) (injectiveCondition_4 o) (matrixInProof_401 o) (subalgebraCanonicalHeights_2 o) (subalgebraCanonicalHeights o) (subalgebraInProof_211 o) (subalgebraInProof_61 o) (subalgebraInProof_80 o) (subalgebraInProof_63 o) (subalgebraInProof_137 o) (subalgebraInProof_158 o) (subalgebraInProof_117 o) (powerSeriesCoefficientNorm o) (etaleLamLogBound o) (logBound_437 o)).2
theorem normIdentityValuationIdentity (o : AllData) : PureShimura.PadicFrobenius.CoprimeMvPolynomialCondition :=
  PureShimura.PadicFrobenius.AutNatTheory.algebraMapAlgebr (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (normIdentity_106 o)
theorem valuationIdentityPairCondition (_o : AllData) : PureShimura.PadicFrobenius.LiftPairCondition_3 :=
  PureShimura.PadicFrobenius.FrobeniusMatrices.valuationIdentity
theorem pairConditionNormIdentity_2 (o : AllData) : PureShimura.PadicFrobenius.MatrixConditionCondition_6 :=
  PureShimura.PadicFrobenius.hInlGt.algebIdentity_5 (pairCondition_8 o) (valuationIdentityPairCondition o) (normIdentity_87 o)
theorem pairConditionNormIdentity_4 (o : AllData) : PureShimura.PadicFrobenius.SubalgebraEndCondition_3 :=
  PureShimura.PadicFrobenius.AutNatTheory.exceptionalSubringMap (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (idealSpanIdealIdentity o) (pairConditionAllData o) (pairCondition_11 o) (topPairCondition o) (normIdentityValuationIdentity o) (normIdentity_106 o) (pairConditionNormIdentity_2 o) (submoduleSubalgebraTop o) (subalgebraInProof_80 o) (submoduleSubalgebra_8 o) (idealSpan_20 o) (normIdentitySubalgebra o)
theorem uniformBoundsPairCondition (o : AllData) : PureShimura.PadicFrobenius.BoxConditionLamCondition :=
  PureShimura.PadicFrobenius.X.uniformBounds_58 (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (idealSpanIdealIdentity o) (pairConditionAllData o) (pairCondition_11 o) (topPairCondition o) (normIdentityValuationIdentity o) (normIdentity_106 o) (pairConditionNormIdentity_2 o) (pairConditionNormIdentity_4 o) (submoduleSubalgebra_8 o) (submoduleSubalgebraTop o) (subalgebraInProof_80 o) (subalgebraInProof_117 o) (subalgebraCanonicalHeights_2 o) (subalgebraCanonicalHeights o)
theorem starIdentityPairCondition (o : AllData) : PureShimura.PadicFrobenius.MeasurableSpaceMeasureCondition :=
  PureShimura.PadicFrobenius.R2Impl.starIdentity (pairConditionAllData o)
theorem pairConditionSelNat (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialSubringCondition_8 :=
  PureShimura.PadicFrobenius.AutNatTheory.subringSubfieldMap_2 (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (idealSpanIdealIdentity o) (pairConditionAllData o) (pairCondition_11 o) (normIdentityAllData o) (starIdentityPairCondition o)
theorem selNatSubalgebra (o : AllData) : PureShimura.PadicFrobenius.CoprimeExistsSingleCondition :=
  PureShimura.PadicFrobenius.Y.selNat (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (subalgebraInProof_80 o) (idealSpanIdealIdentity o) (polynomialIdentityIdealSpan o)
theorem repInrPairCondition (o : AllData) : PureShimura.PadicFrobenius.PtsCardCarrierCondition :=
  PureShimura.PadicFrobenius.AutNatTheory.repInr (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (idealSpanIdealIdentity o) (pairConditionAllData o) (pairCondition_11 o) (normIdentityAllData o) (submoduleSubalgebra_8 o) (selNatSubalgebra o)
theorem pairConditionNormIdentity_3 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialSubalgebraCondition :=
  PureShimura.PadicFrobenius.X.subringSubfieldMap (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (idealSpanIdealIdentity o) (pairConditionAllData o) (pairCondition_11 o) (topPairCondition o) (normIdentityValuationIdentity o) (normIdentity_106 o) (pairConditionNormIdentity_2 o) (pairConditionNormIdentity_4 o) (polynomialIdentityIdealSpan o) (submoduleSubalgebra_8 o) (mulMembershipSubalgebra o)
theorem selSubmoduleYUCondition_2 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialCondition_13 :=
  PureShimura.PadicFrobenius.Y.selSubmodule (yUCondition o) (subgroupZModSubmodule o) (idealSpanIdealIdentity o) (pairConditionAllData o) (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (mulMembershipSubalgebra o) (selGrpYUCondition o)
theorem monoSubfieldPairCondition (o : AllData) : PureShimura.PadicFrobenius.CoprimeMatrixCondition_2 :=
  PureShimura.PadicFrobenius.X.monoSubfield_2 (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (idealSpanIdealIdentity o)
theorem pairConditionNormIdentity (o : AllData) : PureShimura.PadicFrobenius.CoprimeFrameCondition :=
  PureShimura.PadicFrobenius.X.xIdentitySubringMap (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (idealSpanIdealIdentity o) (pairConditionAllData o) (pairCondition_11 o) (topPairCondition o) (normIdentityValuationIdentity o) (normIdentity_106 o) (pairConditionNormIdentity_2 o) (pairConditionNormIdentity_4 o)
theorem subringCondition_36 (o : AllData) : PureShimura.PadicFrobenius.SubringCondition_10 :=
  PureShimura.PadicFrobenius.Y.selDen (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (subalgebraInProof_80 o) (idealSpanIdealIdentity o) (polynomialIdentityIdealSpan o) (pairConditionAllData o) (pairCondition_11 o) (pairCondition_12 o) (pairCondition_8 o) (subalgebraSubalgebraRed_2 o) (pairConditionNormIdentity_2 o) (normIdentity_106 o) (matrixInProof_401 o) (monoSubfieldPairCondition o) (injectiveCondition_4 o) (pairConditionNormIdentity o) (normIdentityValuationIdentity o) (repInrPairCondition o) (pairConditionSelNat o)
theorem submoduleCondition_50 (o : AllData) : PureShimura.PadicFrobenius.SubmoduleCondition_22 :=
  PureShimura.PadicFrobenius.AutNatTheory.subringConditionSubmoduleCondition (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (idealSpanIdealIdentity o) (topPairCondition_2 o) (normIdentity_77 o) (subalgebraSubalgebraRed_2 o) (submoduleSubalgebra_8 o) (selGrpYUCondition o) (submoduleSubalgebraTop_2 o) (uniformBoundsPairCondition o) (pairConditionSelNat o) (repInrPairCondition o) (pairConditionNormIdentity_3 o) (selSubmoduleYUCondition_2 o) (subringCondition_36 o)
theorem subalgebraMatrix_16 (o : AllData) : PureShimura.PadicFrobenius.SubsemiringDepCoprimeCondition :=
  PureShimura.PadicFrobenius.B.withLpEqStar (subalgebraInProof_117 o) (subalgebraCanonicalHeights_2 o) (subalgebraCanonicalHeights o) (matrixInProof_401 o)
theorem subalgebraSubmoduleSubalgebra (o : AllData) : PureShimura.PadicFrobenius.SubringBaseCondition :=
  PureShimura.PadicFrobenius.algebraMapIdentity (idealSpanIdealIdentity o) (submoduleSubfieldNat o) (starIdentitySubalgebra o) (subalgebraInProof_211 o) (mulMembershipSubalgebra o) (submoduleSubalgebra_8 o)
theorem submoduleSubalgebraMatrix (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialAnalyticOnNhdCondition :=
  PureShimura.PadicFrobenius.totalDegreeEqAeval (mulMembershipSubalgebra o) (polynomialIdentityIdealSpan o) (submoduleSubalgebra_8 o) (selGrpYUCondition o) (matrixInProof_401 o)
theorem logPosSubalgebra_2 (o : AllData) : PureShimura.PadicFrobenius.CommuteToSubringCondition :=
  PureShimura.PadicFrobenius.evalEqSum_2 (idealSpanIdealIdentity o)
theorem logPosSubalgebra (o : AllData) : PureShimura.PadicFrobenius.CardNcardCondition_2 :=
  PureShimura.PadicFrobenius.B.logPos_2 (subalgebraInProof_117 o) (subalgebraCanonicalHeights_2 o) (subalgebraCanonicalHeights o) (matrixInProof_401 o) (polynomialIdentityIdealSpan o) (selGrpYUCondition o)
theorem submoduleConditionSubmodule_4 (o : AllData) : PureShimura.PadicFrobenius.IntermediateFieldMatrixCondition_2 :=
  PureShimura.PadicFrobenius.selPara (logPosSubalgebra_2 o) (submoduleCondition_50 o) (mulMembershipSubalgebra o) (polynomialIdentityIdealSpan o) (submoduleSubalgebra_8 o) (selGrpYUCondition o) (submoduleSubalgebraMatrix o) (logPosSubalgebra o)
theorem subalgebraMatrix_12 (o : AllData) : PureShimura.PadicFrobenius.SubringCardCondition_2 :=
  PureShimura.PadicFrobenius.B.existsPrimeRed (subalgebraInProof_117 o) (subalgebraCanonicalHeights_2 o) (subalgebraCanonicalHeights o) (matrixInProof_401 o) (polynomialIdentityIdealSpan o) (selGrpYUCondition o)
theorem selGrpSubalgebraMatrix_3 (o : AllData) : PureShimura.PadicFrobenius.IntermediateFieldMatrixCondition :=
  PureShimura.PadicFrobenius.selGrp_3 (mulMembershipSubalgebra o) (subalgebraMatrix_16 o) (polynomialIdentityIdealSpan o) (submoduleSubalgebraMatrix o) (subalgebraMatrix_12 o)
theorem subgroupZModFullCondition (o : AllData) : PureShimura.PadicFrobenius.LieCondition_2 :=
  PureShimura.PadicFrobenius.subgroupZModSubmodule_5 (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (subgroupZMod_25 o) (subgroupZModSubmodule o)
theorem fullConditionOneBound (o : AllData) : PureShimura.PadicFrobenius.PrimeLieCondition :=
  PureShimura.PadicFrobenius.A.padicNormPLtOne (fullCondition_19 o)
theorem oneBoundSubalgebraMatrix (_o : AllData) : PureShimura.PadicFrobenius.CharZeroCondition_8 :=
  PureShimura.PadicFrobenius.KerPowEqKerPowFinrankOfLeIsUnitOneTheory.finiteDimensionalLeN
theorem oneBoundSubalgebraMatrix_2 (o : AllData) : PureShimura.PadicFrobenius.OfFunCondition_2 :=
  PureShimura.PadicFrobenius.oneBound (mulMembershipSubalgebra o) (subalgebraMatrix_16 o) (polynomialIdentityIdealSpan o) (submoduleSubalgebraMatrix o) (logPosSubalgebra o) (selGrpSubalgebraMatrix_3 o) (subgroupZModFullCondition o) (subgroupZModSubmodule o) (fullConditionOneBound o) (oneBoundSubalgebraMatrix o) (subalgebraInProof_55 o)
theorem subalgebraInProof_166 (_o : AllData) : PureShimura.ChevalleyGroups.SSImpl :=
  PureShimura.ChevalleyGroups.submoduleMatrixSubalgebra_2
theorem torSubalgebra (o : AllData) : PureShimura.PadicFrobenius.TorsionPointsIsOfFinAddOrder :=
  PureShimura.NumberFieldLamCondition.tor (subalgebraInProof_166 o) (idealSpanIdealIdentity o)
theorem subalgebraAlgebIdentity (_o : AllData) : PureShimura.PadicFrobenius.ToSubringCondition_2 :=
  PureShimura.ChevalleyGroups.TwoValMulTheory.algebIdentity
theorem subalgebraValuationBound_5 (_o : AllData) : PureShimura.PadicFrobenius.SubalgebraForAllDataCondition_4 :=
  PureShimura.PadicFrobenius.unfoldIsAlgClosed
theorem subalgebraValuationBound_3 (_o : AllData) : PureShimura.PadicFrobenius.FiniteDimensionalFinrankCondition :=
  PureShimura.PadicFrobenius.algebraMapAlgebraicClosure_5
theorem subalgebraValuationBound_2 (o : AllData) : PureShimura.PadicFrobenius.LocSubfieldCondition :=
  subalgebraValuationBound_5 o (idealSpanIdealIdentity o) (subalgebraValuationBound_3 o)
theorem subalgebraValuationBound_4 (_o : AllData) : PureShimura.PadicFrobenius.IntermediateFieldIsAlgClosed :=
  PureShimura.ChevalleyGroups.TwoValMulTheory.valuationBound_5
theorem subalgebraLow (_o : AllData) : PureShimura.PadicFrobenius.PtsTailGtCondition :=
  PureShimura.ChevalleyGroups.TwoValMulTheory.idealEqLog
theorem subalgebraLow_2 (_o : AllData) : PureShimura.PadicFrobenius.SubringSubCondition_3 :=
  PureShimura.ChevalleyGroups.TwoValMulTheory.low
theorem subalgebraSubalgebraLow_2 (_o : AllData) : PureShimura.PadicFrobenius.SubmoduleSizeNumberFieldCondition :=
  PureShimura.ChevalleyGroups.TwoValMulTheory.sMemEval
theorem subalgebraInProof_139 (_o : AllData) : PureShimura.ChevalleyGroups.ForAllDataIsLocalRingCondition :=
  PureShimura.ChevalleyGroups.smoothHypersurfacesLam
theorem subalgebraSubalgebraLow (o : AllData) : PureShimura.PadicFrobenius.SubringPullCondition :=
  subalgebraSubalgebraLow_2 o (subalgebraInProof_63 o) (subalgebraInProof_139 o)
theorem subalgebraLowSubmodule (o : AllData) : PureShimura.PadicFrobenius.SubMembershipValuationCondition :=
  subalgebraAlgebIdentity o (subalgebraValuationBound_2 o) (subalgebraValuationBound_4 o) (subalgebraLow o) (subalgebraLow_2 o) (subalgebraSubalgebraLow o)
theorem submoduleSubalgebra_4 (_o : AllData) : PureShimura.PadicFrobenius.LiftBijectiveCondition :=
  PureShimura.PadicFrobenius.MvPowerSeriesSliceCondition.algebIdentityImp
theorem submoduleSubalgebra_6 (o : AllData) : PureShimura.PadicFrobenius.SubsemiringDepCondition :=
  PureShimura.PadicFrobenius.submoduleInProof_18.metricStrictBound (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (subalgebraInProof_80 o) (idealSpanIdealIdentity o) (polynomialIdentityIdealSpan o) (submoduleSubalgebra_4 o) (pairCondition_11 o)
theorem submoduleSubalgebra_7 (o : AllData) : PureShimura.PadicFrobenius.ExistsSingleSubringCondition_2 :=
  PureShimura.PadicFrobenius.submoduleInProof_18.natIdealIdentity_2 (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (subalgebraInProof_80 o) (idealSpanIdealIdentity o) (polynomialIdentityIdealSpan o) (pairCondition_12 o)
theorem passSubmoduleSubalgebra_2 (_o : AllData) : PureShimura.PadicFrobenius.PrimesLogCondition :=
  PureShimura.PadicFrobenius.B.isHomogeneousEqSum
theorem passSubmoduleSubalgebra (o : AllData) : PureShimura.PadicFrobenius.PolynomialMonotoneCondition :=
  PureShimura.PadicFrobenius.pass (subalgebraLowSubmodule o) (mulMembershipSubalgebra o) (polynomialIdentityIdealSpan o) (submoduleSubalgebra_8 o) (selGrpYUCondition o) (submoduleSubalgebra_6 o) (submoduleSubalgebra_7 o) (passSubmoduleSubalgebra_2 o)
theorem vIdentitySubalgebra (_o : AllData) : PureShimura.PadicFrobenius.CharZeroCastCondition :=
  PureShimura.NumberFieldLamCondition.vIdentity_7
theorem subalgebraSubalgebraMatrix_2 (o : AllData) : PureShimura.PadicFrobenius.CharZeroMatrixCondition_2 :=
  PureShimura.NumberFieldLamCondition.powEqZero_2 (subalgebraInProof_55 o)
theorem subalgebraMatrixAevalIdentity (_o : AllData) : PureShimura.PadicFrobenius.SubalgebraStdCondition_4 :=
  PureShimura.NumberFieldLamCondition.dEqSingle
theorem subalgebraMatrixAevalIdentity_2 (o : AllData) : PureShimura.PadicFrobenius.SubringCharZeroCondition_3 :=
  PureShimura.PadicFrobenius.mvPolynomialEqAeval_2 (subalgebraMatrix_16 o) (vIdentitySubalgebra o) (subalgebraSubalgebraMatrix_2 o) (subalgebraMatrixAevalIdentity o)
theorem aevalIdentitySubalgebra_2 (o : AllData) : PureShimura.PadicFrobenius.IntermediateFieldPrimesCondition :=
  PureShimura.PadicFrobenius.H.aevalIdentity_4 (subalgebraInProof_55 o)
theorem denSubalgebra (o : AllData) : PureShimura.PadicFrobenius.IsAlgClosedMvPolynomialCondition_2 :=
  PureShimura.PadicFrobenius.H.den (subalgebraInProof_62 o) (subalgebraInProof_55 o)
theorem valuationIdentitySubringLie (o : AllData) : PureShimura.PowerSeriesExpansions.SubringConditionCondition_2 :=
  PureShimura.PowerSeriesExpansions.Q.valuationIdentity (submoduleMatrixCanonicalHeights o) (mvPolynomialCanonicalHeights o) (lieHcMin o)
theorem subringLieBallEval (o : AllData) : PureShimura.PowerSeriesExpansions.MatrixLieCondition_2 :=
  PureShimura.PowerSeriesExpansions.Q.memConnectedComponentInMem (lieTheorSubring_2 o) (subringLie o)
theorem ballEvalSubalgebra (o : AllData) : PureShimura.PowerSeriesExpansions.PolynomialMvPowerSeriesCondition :=
  PureShimura.PowerSeriesExpansions.Q.ballEval (subringLieBallEval o) (lieHcMin o)
theorem subalgebraLieTheor (_o : AllData) : PureShimura.PowerSeriesExpansions.SubalgebraFrameCondition :=
  PureShimura.PowerSeriesExpansions.Q.subalgebraInProof_120
theorem lieTheorProdIdentity (o : AllData) : PureShimura.PowerSeriesExpansions.FrameSubmoduleSubmoduleCondition :=
  PureShimura.PowerSeriesExpansions.Q.addBoundMatrixSubset (lieTheor o) (lieLieTheor o) (ballEvalSubalgebra o)
theorem prodIdentitySubring (o : AllData) : PureShimura.PowerSeriesExpansions.UpdateFielCondition :=
  PureShimura.PowerSeriesExpansions.Q.prodIdentity_2 (subringInProof_46 o) (subgroupZMod_20 o) (mvPolynomialInProof_48 o)
theorem aIdentitySubalgebra (o : AllData) : PureShimura.PowerSeriesExpansions.MatrixPosDefCondition_3 :=
  PureShimura.PowerSeriesExpansions.T.aIdentity (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (subalgebraInProof_80 o) (idealSpanIdealIdentity o) (polynomialIdentityIdealSpan o) (subringLieBallEval o)
theorem subalgebraPairCondition (o : AllData) : PureShimura.PowerSeriesExpansions.SubringCondition_18 :=
  PureShimura.PowerSeriesExpansions.T.mulLePow_8 (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (subalgebraInProof_80 o) (idealSpanIdealIdentity o) (polynomialIdentityIdealSpan o) (subringLieBallEval o) (pairCondition_12 o)
theorem mvPolynomialSubmodule_9 (o : AllData) : PureShimura.PowerSeriesExpansions.SubringConditionSubringCondition :=
  PureShimura.PowerSeriesExpansions.Q.zMemSubmodule (mvPolynomialInProof_48 o)
theorem submoduleInProof_349 (o : AllData) : PureShimura.HeckeWronskians.SubmoduleMvPolynomialCondition_2 :=
  PureShimura.HeckeWronskians.Q.minpolyIdentityCoeff (subringInProof_46 o)
theorem uniformPointsSubring (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialTotalDegreeCondition_11 :=
  PureShimura.PowerSeriesExpansions.Q.uniformPoints_7 (subringInProof_46 o) (subgroupZMod_20 o) (submoduleInProof_349 o) (mvPolynomialCanonicalHeights o)
theorem subalgebraInProof_161 (o : AllData) : PureShimura.PowerSeriesExpansions.LocMvPowerSeriesCondition :=
  PureShimura.PowerSeriesExpansions.mvPolynomialMonomial (idealSpanIdealIdentity o)
theorem subalgebraInProof_183 (o : AllData) : PureShimura.PowerSeriesExpansions.OneCardCondition_2 :=
  PureShimura.PowerSeriesExpansions.T.powerSeriesEqTeichmuller (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (subalgebraInProof_80 o) (idealSpanIdealIdentity o) (polynomialIdentityIdealSpan o) (subringLieBallEval o) (uniformPointsSubring o)
theorem subalgebraSubring_7 (o : AllData) : PureShimura.PowerSeriesExpansions.YUConditionCondition :=
  PureShimura.PowerSeriesExpansions.T.aevalNeIdeal (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (subalgebraInProof_80 o) (idealSpanIdealIdentity o) (polynomialIdentityIdealSpan o)
theorem subringSubgroupZMod_2 (o : AllData) : PureShimura.PowerSeriesExpansions.TopMvPolynomialCondition :=
  PureShimura.PowerSeriesExpansions.Q.baseMvPolynomial (subringInProof_46 o) (subgroupZMod_20 o) (submoduleInProof_349 o) (canonicalHeightsSubgroupZMod o)
theorem subalgebraSubringSubmodule_2 (_o : AllData) : PureShimura.PowerSeriesExpansions.SubmoduleMatrixCondition_12 :=
  PureShimura.PowerSeriesExpansions.M.toPIdentityMapMul
theorem subalgebraSubringSubmodule (o : AllData) : PureShimura.PowerSeriesExpansions.SubmoduleMatrixCondition_11 :=
  PureShimura.PowerSeriesExpansions.M.matrixZeroSmul (subringLieBallEval o)
theorem subalgebraSubringSubmodule_4 (o : AllData) : PureShimura.PowerSeriesExpansions.PowerSeriesConstantCoeffCondition_3 :=
  PureShimura.PowerSeriesExpansions.algebIdentityAbsLe (idealSpanIdealIdentity o)
theorem subalgebraSubringSubmodule_3 (o : AllData) : PureShimura.PowerSeriesExpansions.ElimIsHomogeneousCondition :=
  subalgebraSubring_7 o (polynomialIdentityIdealSpan o) (submoduleSubalgebra_8 o) (submoduleSubfieldNat o) (subringLieBallEval o) (uniformPointsSubring o) (subringSubgroupZMod_2 o) (subalgebraSubringSubmodule_2 o) (subalgebraSubringSubmodule o) (subalgebraSubringSubmodule_4 o) (subalgebraInProof_161 o) (aIdentitySubalgebra o) (subalgebraInProof_183 o)
theorem subalgebraSubgroupZMod (o : AllData) : PureShimura.PowerSeriesExpansions.SubringSubgroupZModCondition_4 :=
  mvPolynomialSubmodule_9 o (polynomialIdentityIdealSpan o) (subringLieBallEval o) (uniformPointsSubring o) (subalgebraInProof_161 o) (aIdentitySubalgebra o) (subalgebraInProof_183 o) (subalgebraSubringSubmodule_3 o) (subalgebraPairCondition o)
theorem subgroupZModSubalgebra_2 (_o : AllData) : PureShimura.PowerSeriesExpansions.SubringConditionPrimeCondition :=
  PureShimura.PowerSeriesExpansions.Q.hopImpl
theorem subgroupZModSubalgebra (o : AllData) : PureShimura.PowerSeriesExpansions.SubringCondition_19 :=
  PureShimura.PowerSeriesExpansions.Q.hknImpl (subgroupZMod_22 o) (subgroupZModTypCondition o) (subgroupZMod_17 o) (subgroupZMod_48 o) (lieCanonicalHeights_2 o)
theorem subalgebraInProof_264 (o : AllData) : PureShimura.PowerSeriesExpansions.SubringMatrixCondition_9 :=
  subgroupZModSubalgebra o (subringLieBallEval o) (uniformPointsSubring o) (subalgebraInProof_161 o) (aIdentitySubalgebra o) (subalgebraSubringSubmodule_3 o)
theorem subalgebraSubmoduleSubalgebra_2 (o : AllData) : PureShimura.PowerSeriesExpansions.SubringCondition_27 :=
  subgroupZModSubalgebra_2 o (polynomialIdentityIdealSpan o) (subringLieBallEval o) (prodIdentitySubring o) (aIdentitySubalgebra o) (subalgebraPairCondition o) (subalgebraSubgroupZMod o) (subalgebraInProof_264 o)
theorem submoduleSubalgebra_2 (o : AllData) : PureShimura.PowerSeriesExpansions.PrimeExistsSingleCondition :=
  PureShimura.PowerSeriesExpansions.Q.subringThreePos_2 (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (canonicalHeightsSubgroupZMod o) (canonicalHeightsMvPolynomial o)
theorem submoduleSubalgebraCore (o : AllData) : PureShimura.PadicFrobenius.BasisIntermediateFieldCondition :=
  valuationIdentitySubringLie o (polynomialIdentityIdealSpan o) (submoduleSubalgebra_6 o) (submoduleSubalgebra_8 o) (subringLieBallEval o) (ballEvalSubalgebra o) (subalgebraLieTheor o) (lieTheorProdIdentity o) (prodIdentitySubring o) (aIdentitySubalgebra o) (subalgebraPairCondition o) (subalgebraSubgroupZMod o) (subalgebraSubmoduleSubalgebra_2 o) (submoduleSubalgebra_2 o)
theorem coreInProof_88 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PadicFrobenius.Core S :=
  ⟨(matrixElim_8 o S), ⟨(subalgebraSubgroupZMod_2 o S), ⟨(subalgebraInProof_250 o), ⟨(submoduleCondition_50 o), ⟨(mulMembershipSubalgebra o), ⟨(polynomialIdentityIdealSpan o), ⟨(subalgebraMatrix_16 o), ⟨(subalgebraSubmoduleSubalgebra o), ⟨(submoduleSubalgebraMatrix o), ⟨(submoduleConditionSubmodule_4 o), ⟨(oneBoundSubalgebraMatrix_2 o), ⟨(torSubalgebra o), ⟨(passSubmoduleSubalgebra o), ⟨(subalgebraMatrixAevalIdentity_2 o), ⟨(aevalIdentitySubalgebra_2 o), ⟨(vIdentitySubalgebra o), ⟨(denSubalgebra o), ⟨(submoduleSubalgebraCore o), ⟨(submoduleSubalgebra_8 o), (subgroupZModSubmodule o)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem subringSubgroupZMod_6 (o : AllData) : PureShimura.PowerSeriesExpansions.PowerSeriesCondition_3 :=
  PureShimura.PowerSeriesExpansions.Q.hb0Impl (subringInProof_46 o) (subgroupZMod_20 o)
theorem subalgebraMatrix_7 (_o : AllData) : PureShimura.PowerSeriesExpansions.MatrixSubMembershipCondition :=
  PureShimura.PowerSeriesExpansions.Q.addIffEqZeroOrPo
theorem subalgebraMatrixSubalgebra (o : AllData) : PureShimura.PadicFrobenius.ValuationSubringIsHomogeneous_4 :=
  subringSubgroupZMod_6 o (uniformPointsSubring o) (subalgebraMatrix_7 o)
theorem subalgebraMatrix_11 (o : AllData) : PureShimura.PadicFrobenius.SubringCardCondition :=
  PureShimura.PadicFrobenius.B.redSelGrp (subalgebraInProof_117 o) (subalgebraCanonicalHeights_2 o) (subalgebraCanonicalHeights o) (matrixInProof_401 o) (polynomialIdentityIdealSpan o) (selGrpYUCondition o)
theorem subalgebraMatrixSubalgebra_4 (o : AllData) : PureShimura.PadicFrobenius.SubringRelativeInequalityAtCondition_2 :=
  PureShimura.PadicFrobenius.hMap_11.selRedGrp (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o) (mvPolynomialHcMin o) (hcMinCoefficientNorm o) (mulMembershipSubalgebra o) (polynomialIdentityIdealSpan o) (submoduleSubalgebraMatrix o) (idealSpanIdealIdentity o) (subalgebraMatrix_11 o) (subalgebraMatrix_16 o) (subalgebraInProof_55 o)
theorem coreSubalgebra (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.ToMonoidHomUnderTheory.PrimeTopCondition S :=
  envRecSubalgebra o S (coreInProof_88 o S) (subalgebraMatrixSubalgebra o) (subalgebraMatrixSubalgebra_4 o)
theorem subalgebraValuation (_o : AllData) : PureShimura.PadicFrobenius.ExtMatrixConditionCondition_2 :=
  PureShimura.PadicFrobenius.integralIdentityIdentity_2
theorem subalgebraValuation_2 (o : AllData) : PureShimura.PowerSeriesExpansions.TopSubalgebraCondition :=
  PureShimura.PowerSeriesExpansions.TrdegOverCondition.subgroupCondition (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (subalgebraInProof_80 o)
theorem valuationSubalgebra (o : AllData) : PureShimura.PowerSeriesExpansions.ColIdentityCardCondition :=
  PureShimura.PadicFrobenius.hInlGt.valuationInProof_5 (topCoefficientNorm_3 o)
theorem subalgebraLieTheor_2 (o : AllData) : PureShimura.PowerSeriesExpansions.GeneralPositionSubalgebraCondition :=
  PureShimura.PowerSeriesExpansions.Q.subringSubmoduleMatrix (subalgebraInProof_166 o)
theorem lieTheorSel (o : AllData) : PureShimura.PowerSeriesExpansions.FrameSubmoduleCondition_2 :=
  PureShimura.PowerSeriesExpansions.Q.addBoundMatrixSubset_2 (lieTheor o) (lieLieTheor o)
theorem selSubgroupZMod_2 (_o : AllData) : PureShimura.PowerSeriesExpansions.SubmoduleLieCondition :=
  PureShimura.PowerSeriesExpansions.Q.submoduleSpanSubset
theorem selSubgroupZMod_3 (o : AllData) : PureShimura.PowerSeriesExpansions.SubmoduleMatrixCondition_9 :=
  PureShimura.PowerSeriesExpansions.M.selInProof_4 (subringLieBallEval o) (subringSubgroupZMod_2 o) (mvPolynomialCanonicalHeights o) (subgroupZModModel o)
theorem selSubgroupZMod (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PowerSeriesExpansions.SubgroupTopCondition_5 S :=
  PureShimura.PowerSeriesExpansions.hMap_17.selInProof_2 (S := S) (subgroupZModSubgroup o) (subgroupZMod_25 o) (subgroupZModSubmodule o) (submoduleMatrixCanonicalHeights o) (mvPolynomialCanonicalHeights o) (lieCanonicalHeights_2 o) (lieHcMin o) (canonicalHeightsMvPolynomial o) (aevalIdentitySubalgebra_2 o) (subringLieBallEval o) (ballEvalSubalgebra o) (lieTheorProdIdentity o) (subalgebraLieTheor_2 o) (lieTheorSel o) (selSubgroupZMod_2 o) (selSubgroupZMod_3 o)
theorem affineHeightLieTheor (o : AllData) : PureShimura.PowerSeriesExpansions.MvPolynomialFiniteDimensional :=
  PureShimura.PowerSeriesExpansions.hMap_17.affineHeightImpl (lieTheor o)
theorem subringCanonicalHeights_13 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.CanonicalHeightsSubringCondition_3 S :=
  PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory.baseThreePos_2 (S := S) (subringInProof_46 o) (canonicalHeights_7 o) (lieLieTheor o)
theorem forAllDataLow (o : AllData) : PureShimura.Z.SubringSubCondition_3 :=
  PureShimura.Z.ForAllDataInProof.low (subringInProof_46 o) (subringLie o) (subringInProof_87 o)
theorem forAllDataSubring (o : AllData) : PureShimura.H.BaseExpCondition :=
  PureShimura.Z.ForAllDataInProof.sysFullLow (subringInProof_46 o) (subringLie o) (subringInProof_87 o)
theorem frameInlGt (_o : AllData) : PureShimura.SpecialClosureComplexity.MvPolynomialExpCondition_2 :=
  PureShimura.SpecialClosureComplexity.expAevalIdentity.normLePow
theorem frameInProof_69 (o : AllData) : PureShimura.SpecialClosureComplexity.topInProof_5 :=
  PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory.existsLeNatAbs (powerSeriesCoefficientNorm o)
theorem inlGtSubringCount (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.IsCompactNNRealCondition S :=
  PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition.inlGt (S := S) (allDataHcomapRange o) (lieTheorSubring o) (subringCount o) (findLie o) (subringLie o) (lieSubringLie o) (subringInProof_46 o) (forAllDataLow o) (forAllDataSubring o) (frameInlGt o) (frameInProof_69 o)
theorem subringLie_7 (_o : AllData) : PureShimura.SpecialClosureComplexity.SubmoduleCompletionMatrixCondition :=
  PureShimura.SpecialClosureComplexity.MulLtMulOfLtOfLeAscFactorialEqTheory.rangeEqSub
theorem subringLieMvPolynomial (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.IsAlgebraicSubringCondition_2.EqvCondition_2 S :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.mvPolynomialLogPos (S := S) (subringLie o)
theorem mvPolynomialSubringLie_2 (_o : AllData) : PureShimura.InvariantKernel.SpanCondition :=
  PureShimura.W.BaseChangeLmulCharpolyBaseChangeTheory.mvPolynomialLin
theorem mvPolynomialSubringLie_3 (_o : AllData) : PureShimura.IsAlgebraicSubringCondition_2.UnivAlgebraicNumbersCondition :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.rangeNatDegree_10
theorem mvPolynomialSubringLie (o : AllData) : PureShimura.IsAlgebraicSubringCondition_2.IsHomogeneousEvalCondition_5 :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.mvPolynomialInProof_7 (subringLie o) (lieLieTheor o) (mvPolynomialSubringLie_3 o)
theorem engelBoundSubmoduleSubmodule_3 (o : AllData) : PureShimura.IsAlgebraicSubringCondition_2.MatrixPullCondition :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.pull (lieInProof_11 o) (lieInProof_10 o) (subringLie o)
theorem submoduleSubringLie (o : AllData) : PureShimura.AlgebraicCoordinates.HImageDisjointAckConditionCondition :=
  GivenLeafTheory.submoduleInProof_169 (subringLie o)
theorem allDataLieTheor (o : AllData) : PureShimura.AlgebraicCoordinates.ElimMvPolynomialCondition :=
  PureShimura.AlgebraicCoordinates.AntilipschitzIsBoundedPreimageTheory.adjoinIffDetMatrix (lieInProof_11 o) (lieInProof_10 o) (subringLie o)
theorem subgroupZModLieTheor (_o : AllData) : PureShimura.InvariantKernel.IsHomogeneousAevalCondition :=
  PureShimura.InvariantKernel.A.mvPolynomialIdentity_8
theorem subringCondition_13 (o : AllData) : PureShimura.FixedLocusForms.SubsemiringDepCoprimeCondition :=
  (PureShimura.ArithmeticBoundConditionCondition.withLpEqStar (subgroupZModLieTheor o)).1
theorem subringSubringLie (o : AllData) : PureShimura.InvariantKernel.ModelClosedConditionCondition :=
  PureShimura.InvariantKernel.A.pullIffSubring (subringInProof_46 o) (subringLie o)
theorem ackBoundCardFactorial (o : AllData) : PureShimura.InvariantKernel.PrimrecPrimrecRelCondition_2 :=
  PureShimura.SupportMonomialDegCondition.ackBound (subringSubringLie o)
theorem cardFactorial_19 (_o : AllData) : PureShimura.InvariantKernel.ContainsSpecialLinearCardCondition_4 :=
  PureShimura.InvariantKernel.adjugateInProof
theorem cardFactorial_18 (o : AllData) : PureShimura.InvariantKernel.MatrixConditionMatrixCondition_3 :=
  PureShimura.InvariantKernel.U.noneInProof_2 (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o)
theorem cardFactorialCanonicalHeights_3 (_o : AllData) : PureShimura.InvariantKernel.InfDistCondition_3 :=
  PureShimura.InvariantKernel.cardFactorial_14
theorem cardFactorialCanonicalHeights_2 (o : AllData) : PureShimura.InvariantKernel.CardMatrixConditionCondition :=
  cardFactorial_18 o (ackBoundCardFactorial o) (cardFactorialCanonicalHeights_3 o)
theorem canonicalHeightsSubring_9 (_o : AllData) : PureShimura.InvariantKernel.MatrixConditionLieCondition :=
  PureShimura.InvariantKernel.U.mulPosCastPos
theorem canonicalHeightsSubring_7 (o : AllData) : PureShimura.InvariantKernel.FinrankAddSubgroupCondition :=
  PureShimura.InvariantKernel.H.canonicalHeights_10 (canonicalHeightsSubring_9 o)
theorem subringSubringLie_9 (_o : AllData) : PureShimura.InvariantKernel.DetCardCondition :=
  PureShimura.InvariantKernel.cardHaveI
theorem subringSubringLie_13 (o : AllData) : PureShimura.InvariantKernel.SubmoduleSubmoduleSubringCondition :=
  PureShimura.AutomorphicForms.G.I.mvPolynomialCondInr (subringSubgroupZMod o) (lieLieTheor o) (subringLie o) (subringCondition_13 o) (ackBoundCardFactorial o) (cardFactorial_19 o) (cardFactorialCanonicalHeights_2 o) (canonicalHeightsSubring_9 o) (canonicalHeightsSubring_7 o) (subringSubringLie_9 o)
theorem subringCondition_12 (o : AllData) : PureShimura.FixedLocusForms.SubringMatrixCondition_4 :=
  PureShimura.FixedLocusForms.ModCastBetaReduceTheory.supportGtLog_2 (subringSubgroupZMod o) (mvPolynomialInProof_233 o) (mvPolynomialInProof_190 o) (mvPolynomialInProof_231 o) (subringInProof_100 o) (lieLieTheor o) (mvPolynomialInProof_164 o)
theorem polynomialIdentitySubmoduleMatrix (o : AllData) : PureShimura.Z.MatrixSubmoduleCondition_2 :=
  PureShimura.Z.submonoidCondition.linearIndependentEqInl (subringInProof_46 o)
theorem subsingletonElimInProof_7 (o : AllData) : PureShimura.InvariantKernel.J.MatrixSubmoduleCondition_2 :=
  PureShimura.InvariantKernel.J.linearIndependentEqInl (polynomialIdentitySubmoduleMatrix o)
theorem subsingletonElimSubring (_o : AllData) : PureShimura.InvariantKernel.IsOpenConvexCondition_3 :=
  PureShimura.InvariantKernel.subsingletonElimInProof_4
theorem subringSubringLie_12 (_o : AllData) : PureShimura.InvariantKernel.MatrixConditionSubringCondition_4 :=
  PureShimura.InvariantKernel.ToIsHausdorffIsRegularTheory.idealOfVarsIdeal
theorem subringSubringLie_3 (o : AllData) : PureShimura.InvariantKernel.IsOpenConvexCondition_4 :=
  subringSubringLie_12 o (subsingletonElimSubring o)
theorem subringSubringLie_15 (o : AllData) : PureShimura.InvariantKernel.MatrixConditionSubringCondition_3 :=
  PureShimura.InvariantKernel.EmbeddingDimAddSubgroupToOverData.toSubringAddBound_2 (subringInProof_46 o) (subringLie o)
theorem lieTheorLie_2 (o : AllData) : PureShimura.InvariantKernel.MvPolynomialSpanBoundCondition :=
  PureShimura.InvariantKernel.J.supportMemIdeal (lieTheor o) (lieLieTheor_3 o) (lieInProof_11 o) (lieInProof_10 o) (lieInProof_14 o) (canonicalHeights_7 o) (subringInProof_46 o) (subringLie o) (lieSubringLie o) (subringInProof_87 o) (subringInProof_70 o) (subsingletonElimInProof_7 o) (subgroupZMod_24 o) (subsingletonElimSubring o) (subringSubgroupZMod o) (subringSubringLie_3 o) (subringSubringLie_15 o)
theorem subringSubringLie_10 (o : AllData) : PureShimura.InvariantKernel.ContainsSpecialLinearCondition_2 :=
  PureShimura.InvariantKernel.onePoint_31.addBoundCanonicalHeights (subringInProof_46 o) (subringLie o) (subringLieTheor o)
theorem lieTheorCanonicalHeights_6 (o : AllData) : PureShimura.InvariantKernel.ConeConditionSubringCondition :=
  PureShimura.InvariantKernel.J.singleMembershipMulIdentity (lieTheor o) (canonicalHeights_7 o) (lieLieTheor o) (subringInProof_46 o) (subringInProof_87 o) (subringInProof_102 o) (subringInProof_70 o) (metricBallSubring o)
theorem allDataSubringCondition (o : AllData) : PureShimura.InvariantKernel.FlipClosedCondition :=
  PureShimura.InvariantKernel.A.algebraicIndependentEqZero (subringInProof_46 o) (subringLie o)
theorem uniformPoints_216 (o : AllData) : PureShimura.InvariantKernel.ValuationSubringOverCondition_3 :=
  PureShimura.SupportMonomialDegCondition.uniformPoints_6 (subringSubringLie o)
theorem allData_12 (_o : AllData) : PureShimura.InvariantKernel.SubmoduleMatrixAlgebraicCondition_2 :=
  PureShimura.InvariantKernel.A.qDvdG
theorem allDataTendstoComap_3 (_o : AllData) : PureShimura.InvariantKernel.InfDistCondition_2 :=
  PureShimura.InvariantKernel.U.spanIdentityMatrix
theorem allDataTendstoComap (_o : AllData) : PureShimura.InvariantKernel.MatrixConditionMatrixCondition_2 :=
  PureShimura.InvariantKernel.U.oneLeInvMul
theorem allDataTendstoComap_2 (o : AllData) : PureShimura.InvariantKernel.SubsemiringDepMatrixCondition :=
  allDataTendstoComap_3 o (ackBoundCardFactorial o) (cardFactorialCanonicalHeights_2 o) (allDataTendstoComap o)
theorem tendstoComapAllData (_o : AllData) : PureShimura.InvariantKernel.InfDistCondition_4 :=
  PureShimura.InvariantKernel.H.tendstoComap_2
theorem allDataNhdsCondition_2 (_o : AllData) : PureShimura.InvariantKernel.DifferentiableOnTendstoCondition :=
  PureShimura.InvariantKernel.isOpenIsOpenLt_2
theorem allDataNhdsCondition_3 (_o : AllData) : PureShimura.InvariantKernel.ContainsSpecialLinearElimCard_2 :=
  PureShimura.InvariantKernel.H.mvPolynomialEqLam
theorem allDataNhdsCondition (o : AllData) : PureShimura.InvariantKernel.MatrixLieCondition :=
  tendstoComapAllData o (allDataSubringCondition o) (cardFactorialCanonicalHeights_2 o) (allDataTendstoComap o) (canonicalHeightsSubring_9 o) (allDataNhdsCondition_2 o) (allDataNhdsCondition_3 o)
theorem nhdsCondition (_o : AllData) : PureShimura.InvariantKernel.NhdsCondition :=
  PureShimura.InvariantKernel.E.mulEqZero
theorem redMapAllData (o : AllData) : PureShimura.InvariantKernel.IdealInrInlCondition :=
  PureShimura.InvariantKernel.redMap (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o)
theorem uniformPointsAllData (_o : AllData) : PureShimura.InvariantKernel.IsFieldAdjoinCondition_2 :=
  PureShimura.InvariantKernel.E.isMaximalIffAlgebraMap
theorem uniformPoints_241 (_o : AllData) : PureShimura.InvariantKernel.BallSubmoduleSubmoduleCondition :=
  PureShimura.InvariantKernel.isHermitianConjTransposeEq
theorem uniformPoints_255 (o : AllData) : PureShimura.InvariantKernel.MapsToBallCondition :=
  uniformPointsAllData o (subgroupZModLieTheor o) (uniformPoints_241 o)
theorem uniformPointsMatrixCondition (_o : AllData) : PureShimura.InvariantKernel.IsFieldAdjoinCondition :=
  PureShimura.NumberFieldLamCondition.existsMemPtsSubMembership
theorem uniformPointsMatrixCondition_3 (o : AllData) : PureShimura.W.PolynomialEvalCondition :=
  nhdsCondition o (allDataSubringCondition o) (subringSubringLie o) (subgroupZModLieTheor o) (ackBoundCardFactorial o) (uniformPoints_216 o) (redMapAllData o) (uniformPoints_255 o) (uniformPointsMatrixCondition o)
theorem matrixConditionSubring_2 (o : AllData) : PureShimura.InvariantKernel.MatrixConditionConeCondition :=
  PureShimura.InvariantKernel.matrixCondition_43 (subringInProof_46 o) (subringLie o)
theorem matrixCondition_76 (_o : AllData) : PureShimura.InvariantKernel.MatrixConditionMemPtsCondition :=
  PureShimura.InvariantKernel.torsionPointsFactorial
theorem matrixConditionConeCondition (_o : AllData) : PureShimura.InvariantKernel.PosDefCardCondition :=
  PureShimura.InvariantKernel.posSemidefEqZeroOrPos
theorem matrixCondition_73 (o : AllData) : PureShimura.InvariantKernel.matrixCondition_8 :=
  matrixCondition_76 o (subringSubringLie o) (ackBoundCardFactorial o) (matrixConditionConeCondition o)
theorem coneConditionMatrixCondition (_o : AllData) : PureShimura.InvariantKernel.MemPtsSubMembershipCondition :=
  PureShimura.InvariantKernel.unfoldCastNonneg
theorem coneCondition_18 (o : AllData) : PureShimura.InvariantKernel.ConeCondition :=
  matrixConditionSubring_2 o (subringSubringLie o) (ackBoundCardFactorial o) (matrixCondition_73 o) (coneConditionMatrixCondition o)
theorem uniformPointsConeCondition (_o : AllData) : PureShimura.InvariantKernel.InfDistCondition :=
  PureShimura.InvariantKernel.U.submonoidValuePos
theorem uniformPointsConeCondition_3 (o : AllData) : PureShimura.InvariantKernel.BinaryPolynomialTopCondition :=
  uniformPointsConeCondition o (ackBoundCardFactorial o) (coneConditionMatrixCondition o)
theorem uniformPointsConeCondition_2 (o : AllData) : PureShimura.InvariantKernel.SubringLinearIndependentCondition_2 :=
  lieTheorCanonicalHeights_6 o (allDataSubringCondition o) (subringSubringLie o) (subgroupZModLieTheor o) (ackBoundCardFactorial o) (uniformPoints_216 o) (allData_12 o) (allDataTendstoComap_2 o) (allDataNhdsCondition o) (uniformPointsMatrixCondition_3 o) (coneCondition_18 o) (uniformPointsConeCondition_3 o)
theorem submoduleField_6 (_o : AllData) : PureShimura.E.submoduleField :=
  PureShimura.E.canonicalHeights_2
theorem dimCanonicalHeights (o : AllData) : PureShimura.InvariantKernel.LieCardCondition :=
  PureShimura.InvariantKernel.J.dim (canonicalHeights_7 o) (lieLieTheor o) (subringInProof_46 o) (subringLie o) (submoduleInProof_349 o) (subringSubgroupZMod o) (subringSubringLie_13 o) (subringCondition_12 o) (lieTheorLie_2 o) (uniformPointsConeCondition_2 o) (submoduleField_6 o)
theorem subringConditionAllData (o : AllData) : PureShimura.InvariantKernel.ClosureRangeCondition :=
  PureShimura.InvariantKernel.H.mvPolynomialIffAeval (subringLie o) (lieSubringLie o) (subringInProof_70 o) (ackBoundCardFactorial o)
theorem supIdentityLieTheor (o : AllData) : PureShimura.InvariantKernel.IsAlgClosedAlgCondition :=
  PureShimura.InvariantKernel.J.supIdentity (lieTheor o) (lieInProof_11 o) (lieInProof_10 o) (canonicalHeights_7 o) (lieLieTheor o) (subringInProof_46 o) (subringLie o) (subringSubgroupZMod o) (subringSubringLie_13 o) (subringCondition_12 o) (lieTheorLie_2 o) (subringSubringLie_10 o) (dimCanonicalHeights o) (subringConditionAllData o)
theorem subalgebraInProof_164 (o : AllData) : PureShimura.ChevalleyGroups.CharZeroSubmoduleCondition_2 :=
  PureShimura.ChevalleyGroups.Decompositions.aevalEqZero_16 (subringSubgroupZMod o) (submoduleMatrixCanonicalHeights o) (uniformBoundsSubringLie o) (canonicalHeights_7 o) (canonicalHeightsMvPolynomial o) (lieCanonicalHeights_2 o) (subgroupZMod_14 o)
theorem forAllData_17 (o : AllData) : PureShimura.AlgebraicCoordinates.ForAllDataInProof.MatrixDecData :=
  ⟨(subringInProof_46 o), (subringLie o), (lieSubringLie o), (subringInProof_70 o), (lieLieTheor o), (schemeSettingHcHbase o), (schemeSettingCoefficientNorm o), (subalgebraInProof_164 o), (derivationCondition_4 o)⟩
theorem forAllDataSubgroupZMod (o : AllData) : PureShimura.InvariantKernel.EvalExpCondition :=
  PureShimura.AlgebraicCoordinates.ForAllDataInProof.subringEqOne (forAllData_17 o) (coneConditionMatrixCondition o)
theorem subgroupZModCardFactorial_2 (_o : AllData) : PureShimura.FixedLocusForms.AevalIffDetCondition :=
  PureShimura.FixedLocusForms.ModCastBetaReduceTheory.evalNeZero_5
theorem subgroupZModCardFactorial (o : AllData) : PureShimura.FixedLocusForms.SubsemiringDepMatrixCondition_5 :=
  PureShimura.FixedLocusForms.subInProof_13.mulNonsingInvCancelLeftDetSmul (lieLieTheor o) (subgroupZMod_14 o) (coneConditionMatrixCondition o) (cardFactorial_19 o) (uniformPointsConeCondition_3 o) (allDataTendstoComap_2 o)
theorem subringSubringCondition_9 (o : AllData) : PureShimura.FixedLocusForms.SubsemiringDepAevalIffCondition_3 :=
  PureShimura.FixedLocusForms.MatrixPosDefCondition.expMemC_2 (subringInProof_46 o) (subringSubringLie o) (subringCondition_13 o)
theorem cardFactorialNumDen (o : AllData) : PureShimura.FixedLocusForms.MatrixSubsemiringDepCondition :=
  PureShimura.FixedLocusForms.MatrixPosDefCondition.addBoundMvPolynomial (coneConditionMatrixCondition o) (cardFactorial_19 o) (allDataTendstoComap_2 o)
theorem numDenBinaryPolynomial_2 (o : AllData) : PureShimura.InvariantKernel.SubringSubalgebraCondition_2 :=
  PureShimura.InvariantKernel.T.renameLeAdd (schemeSettingSubmoduleMatrix_2 o)
theorem numDenBinaryPolynomial (_o : AllData) : PureShimura.InvariantKernel.SubmoduleMvPolynomialCondition_2 :=
  PureShimura.InvariantKernel.numDen_8
theorem binaryPolynomial_11 (_o : AllData) : PureShimura.BinaryPolynomialImpl.LieAlgebraIsKillingCondition :=
  PureShimura.BinaryPolynomialImpl.W.addLeMax_2
theorem aIdentityBinaryPolynomial_3 (o : AllData) : PureShimura.FixedLocusForms.MatrixPosDefCondition_3 :=
  PureShimura.LT.A.AddSubmonoidSubmoduleCarrier.aIdentity (binaryPolynomial_11 o)
theorem submoduleSystem_24 (o : AllData) : PureShimura.FixedLocusForms.ContainsSpecialLinearAevalIff :=
  PureShimura.FixedLocusForms.Bc.mapMapEvalEq (ackBoundCardFactorial o) (uniformPointsMatrixCondition o)
theorem submoduleSystemSubmoduleSystem (o : AllData) : PureShimura.FixedLocusForms.BaseVarArithmeticActionCondition :=
  PureShimura.FixedLocusForms.sourceInProof.normLeC (uniformPointsMatrixCondition o) (submoduleSystem_24 o)
theorem submoduleSystemCardFactorial (_o : AllData) : PureShimura.FixedLocusForms.MatrixAevalIffCondition_3 :=
  PureShimura.FixedLocusForms.TraceFormEmbeddings.mvPolynomialEqT
theorem cardFactorialSubringCondition (o : AllData) : PureShimura.FixedLocusForms.CardAlgOfSizeCondition :=
  submoduleSystemCardFactorial o (subgroupZModLieTheor o) (ackBoundCardFactorial o) (coneConditionMatrixCondition o) (cardFactorial_19 o) (allDataTendstoComap_2 o) (subringCondition_13 o)
theorem pairPosUniformPoints (o : AllData) : PureShimura.FixedLocusForms.MatrixAevalIffCondition_2 :=
  PureShimura.FixedLocusForms.CentralizerPairTheory.pairPos (aIdentityBinaryPolynomial_3 o)
theorem uniformPoints_186 (_o : AllData) : PureShimura.FixedLocusForms.SubalgebraEndCondition_2 :=
  PureShimura.FixedLocusForms.OperatorTraceMulCommTheory.mulEqPow_2
theorem uniformPointsEvalIdentity (o : AllData) : PureShimura.FixedLocusForms.UniformUniformBoundsCondition :=
  PureShimura.FixedLocusForms.uniformPoints_10 (numDenBinaryPolynomial o)
theorem evalIdentitySubringCondition_2 (o : AllData) : PureShimura.MulLeftRightNsmulMemTheory.CutOutInWeightMatrixCondition :=
  PureShimura.MulLeftRightNsmulMemTheory.cutPair (aIdentityBinaryPolynomial_3 o) (subgroupZModCardFactorial o)
theorem evalIdentitySubringCondition (o : AllData) : PureShimura.FixedLocusForms.AddSubgroupSubgroupCondition :=
  PureShimura.FixedLocusForms.hMap_24.evalIdentity_61 (subringCondition_13 o) (numDenBinaryPolynomial o) (aIdentityBinaryPolynomial_3 o) (submoduleSystemSubmoduleSystem o) (cardFactorialSubringCondition o) (pairPosUniformPoints o) (uniformPoints_186 o) (uniformPointsEvalIdentity o) (submoduleSystem_24 o) (evalIdentitySubringCondition_2 o)
theorem maxNumCoefficientNorm (o : AllData) : PureShimura.InvariantKernel.AnalyticOnNhdSymCondition :=
  PureShimura.InvariantKernel.R.maxNumInProof (subringSubringLie o)
theorem coefficientNormInProof_31 (_o : AllData) : PureShimura.InvariantKernel.PosDefSubmoduleCondition :=
  PureShimura.InvariantKernel.factorialHspan
theorem evalGtCardFactorial (_o : AllData) : PureShimura.InvariantKernel.InfDistCondition_5 :=
  PureShimura.InvariantKernel.U.uncurryInProof
theorem evalGtCardFactorial_2 (_o : AllData) : PureShimura.InvariantKernel.CharZeroFamCondition_2 :=
  PureShimura.SupportMonomialDegCondition.evalGt
theorem cardFactorialCoefficientNorm_3 (o : AllData) : PureShimura.InvariantKernel.SubsemiringDepAevalIffCondition_2 :=
  evalGtCardFactorial o (ackBoundCardFactorial o) (coneConditionMatrixCondition o) (cardFactorial_19 o) (evalGtCardFactorial_2 o)
theorem cardFactorialCoefficientNorm_5 (o : AllData) : PureShimura.FixedLocusForms.SubmonoidEndMatrixCondition :=
  PureShimura.InvariantKernel.R.onePosOneMul_2 (subringSubringLie o) (schemeSettingHcHbase o) (ackBoundCardFactorial o) (coneConditionMatrixCondition o) (cardFactorial_19 o) (coefficientNormInProof_31 o) (allDataTendstoComap_2 o) (cardFactorialCoefficientNorm_3 o)
theorem inlIdentityCardFactorial (o : AllData) : PureShimura.InvariantKernel.CoreConditionArithmeticAction_3 :=
  PureShimura.InvariantKernel.R.inlIdentity_10 (subringSubringLie o) (schemeSettingHcHbase o)
theorem cardFactorialCoefficientNorm_6 (o : AllData) : PureShimura.InvariantKernel.SubmonoidEndMatrixCondition_2 :=
  PureShimura.InvariantKernel.R.mvPolynomialIdeal_5 (subringSubringLie o)
theorem cardFactorialCoefficientNorm_4 (o : AllData) : PureShimura.InvariantKernel.MatrixInjOnCondition :=
  cardFactorialCoefficientNorm_6 o (schemeSettingHcHbase o) (ackBoundCardFactorial o) (coneConditionMatrixCondition o) (cardFactorial_19 o)
theorem cardFactorialCoefficientNorm_2 (o : AllData) : PureShimura.InvariantKernel.IntermediateFieldAevalIffCondition :=
  inlIdentityCardFactorial o (ackBoundCardFactorial o) (coneConditionMatrixCondition o) (cardFactorial_19 o) (allDataTendstoComap_2 o) (cardFactorialCoefficientNorm_3 o) (coefficientNormInProof_31 o) (cardFactorialCoefficientNorm_4 o)
theorem coefficientNormSubIff_3 (_o : AllData) : PureShimura.FixedLocusForms.MatrixSubsemiringDepCondition_2 :=
  PureShimura.InvariantKernel.R.dvdOfMulRightDvdDvdOfMulLeftDvdMap
theorem coefficientNormSubIff_4 (o : AllData) : PureShimura.InvariantKernel.CastTraceCondition :=
  PureShimura.InvariantKernel.T.basePowBound (schemeSettingSubmoduleMatrix_2 o) (schemeSettingHcHbase o) (coefficientNormInProof_7 o) (subIff_41 o)
theorem allData_11 (_o : AllData) : PureShimura.InvariantKernel.DetRankCondition :=
  PureShimura.InvariantKernel.T.topEqAlg
theorem allDataAllData_5 (o : AllData) : PureShimura.InvariantKernel.CardConditionSpanBoundCondition :=
  PureShimura.InvariantKernel.T.polynomialMvPolynomial (schemeSettingSubmoduleMatrix_2 o)
theorem allDataAllData (_o : AllData) : PureShimura.InvariantKernel.SpectrumCastCondition :=
  PureShimura.InvariantKernel.MapPolynomialAevalOfNonemptyTheory.powEqNatDegree
theorem allDataSubringCount (o : AllData) : PureShimura.InvariantKernel.ContainsSpecialLinearCardCondition_2 :=
  allData_11 o (allDataAllData_5 o) (allDataAllData o)
theorem subringCount_2 (o : AllData) : PureShimura.FixedLocusForms.DetSubmonoidEndCondition :=
  coefficientNormSubIff_3 o (coneConditionMatrixCondition o) (cardFactorialCoefficientNorm_4 o) (coefficientNormSubIff_4 o) (allDataSubringCount o)
theorem subringCountDen (o : AllData) : PureShimura.InvariantKernel.CoreConditionArithmeticAction :=
  PureShimura.InvariantKernel.R.idealInlInr (schemeSettingHcHbase o) (coneConditionMatrixCondition o) (allDataTendstoComap_2 o)
theorem subringCountSubringCondition (o : AllData) : PureShimura.InvariantKernel.IsAlgClosedMvPolynomialCondition :=
  PureShimura.InvariantKernel.U.logHeightBound (schemeSettingSubmoduleMatrix_2 o) (schemeSettingHcHbase o) (lieTheorSubring o) (subringCount o) (subringCountDen o)
theorem subringCondition_14 (o : AllData) : PureShimura.FixedLocusForms.SubringCondition_3 :=
  PureShimura.FixedLocusForms.ModCastBetaReduceTheory.subringCondition_7 (subringSubgroupZMod o) (mvPolynomialInProof_233 o) (mvPolynomialInProof_190 o) (mvPolynomialInProof_231 o) (subringInProof_100 o) (lieLieTheor o)
theorem subringCondition_25 (o : AllData) : PureShimura.InvariantKernel.U.SubmonoidEndIntermediateField_2 :=
  PureShimura.InvariantKernel.U.contDiffAtInProof_2 (schemeSettingSubmoduleMatrix_2 o) (schemeSettingHcHbase o) (submoduleMatrixIdealCondition o) (lieLieTheor o) (allDataLieTheor o) (numDenBinaryPolynomial_2 o) (subringCountDen o) (subringCountSubringCondition o) (subringCondition_14 o) (dimCanonicalHeights o) (subringSubringLie_13 o) (subringConditionAllData o)
theorem uniformPointsSubring_2 (_o : AllData) : PureShimura.InvariantKernel.MatrixConditionMatrixCondition_4 :=
  PureShimura.InvariantKernel.torsionPoints_16
theorem uniformPointsSubring_3 (o : AllData) : PureShimura.W.AnalyticOnNhdSubringCondition :=
  uniformPointsSubring_2 o (subringSubringLie o) (ackBoundCardFactorial o) (uniformPoints_216 o)
theorem subringConeCondition (o : AllData) : PureShimura.FixedLocusForms.V.AddBoundCondition :=
  PureShimura.FixedLocusForms.V.inlGtMulIdentity (subringInProof_46 o) (lieLieTheor o) (subringSubringLie o) (ackBoundCardFactorial o) (allDataTendstoComap_2 o) (uniformPointsConeCondition_3 o) (allDataNhdsCondition o) (uniformPointsSubring_3 o) (coneCondition_18 o)
theorem cardIdentitySubmoduleMatrix_2 (o : AllData) : PureShimura.InvariantKernel.FlipConditionCondition_2 :=
  PureShimura.FixedLocusForms.V.constOfNotNot (subringConeCondition o) (cardFactorialCoefficientNorm_3 o)
theorem cardIdentitySubmoduleMatrix (o : AllData) : PureShimura.InvariantKernel.U.ContainsSpecialLinearSubmonoidEnd :=
  PureShimura.InvariantKernel.FiniteDimensionalCardInjAckData.cardIdentity (submoduleMatrixCoefficientNorm_4 o) (submoduleMatrix_39 o) (lieLieTheor o) (subringInProof_46 o) (subringInProof_52 o) (numDenBinaryPolynomial_2 o) (allDataAllData_5 o) (subringCountDen o) (subringCountSubringCondition o) (subringCondition_25 o) (dimCanonicalHeights o) (subringSubringLie_10 o) (cardIdentitySubmoduleMatrix_2 o)
theorem subringConditionSubmoduleSystem (o : AllData) : PureShimura.FixedLocusForms.ModCastBetaReduceTheory.NumberFieldSubmoduleCondition :=
  PureShimura.FixedLocusForms.ModCastBetaReduceTheory.fixedFieldMemIcc (subgroupZModLieTheor o) (subringCondition_13 o) (uniformPointsConeCondition_3 o) (allDataTendstoComap_2 o) (submoduleSystem_24 o)
theorem triMulIdentity (_o : AllData) : PureShimura.FixedLocusForms.NormedAddCommGroupNormedSpace_16 :=
  PureShimura.FixedLocusForms.triImpl
theorem mulIdentitySubmoduleSystem (_o : AllData) : PureShimura.FixedLocusForms.SubsemiringDepMatrixCondition_3 :=
  PureShimura.FixedLocusForms.Bc.mulIdentity_8
theorem submoduleSystemSubring_2 (o : AllData) : PureShimura.FixedLocusForms.ForAllDataMatrixCondition_3 :=
  PureShimura.FixedLocusForms.hbcInProof (allDataSubringCondition o) (subringSubringLie o) (allData_12 o) (uniformPointsMatrixCondition_3 o) (submoduleSystem_24 o) (mulIdentitySubmoduleSystem o)
theorem subringUniformPoints (o : AllData) : PureShimura.FixedLocusForms.SubMembershipMatrixCondition :=
  PureShimura.FixedLocusForms.V.mulEqZero_3 (subringInProof_46 o) (subringSubringLie o) (ackBoundCardFactorial o) (uniformPoints_216 o) (triMulIdentity o) (allDataTendstoComap_2 o) (uniformPointsConeCondition_3 o) (allDataNhdsCondition o) (uniformPointsSubring_3 o) (coneCondition_18 o) (submoduleSystemSubring_2 o) (submoduleSystem_24 o)
theorem forAllDataBijectiveIdentity (_o : AllData) : PureShimura.FixedLocusForms.ExpConditionForAllDataCondition :=
  PureShimura.FixedLocusForms.hSHD
theorem forAllDataBijectiveIdentity_2 (o : AllData) : PureShimura.InvariantKernel.SubmoduleMatrixAlgebraicCondition :=
  PureShimura.AlgebraicCoordinates.ForAllDataInProof.bijectiveIdentity (forAllData_17 o) (coneConditionMatrixCondition o)
theorem haveITorsionPoints_2 (_o : AllData) : PureShimura.InvariantKernel.SubmoduleCardCondition_2 :=
  PureShimura.InvariantKernel.tendstoPowConstMulConstPowOfAbsLt
theorem haveITorsionPoints_4 (_o : AllData) : PureShimura.InvariantKernel.SubmoduleAlgCondition :=
  PureShimura.InvariantKernel.haveIInProof_2
theorem torsionPointsProj (_o : AllData) : PureShimura.InvariantKernel.BallDifferentiableOnCondition_2 :=
  PureShimura.InvariantKernel.torsionPoints_10
theorem projSubring (o : AllData) : PureShimura.InvariantKernel.FinrankSubringCondition :=
  torsionPointsProj o (subringSubringLie o) (subgroupZModLieTheor o) (ackBoundCardFactorial o) (matrixConditionConeCondition o)
theorem projSubring_3 (o : AllData) : PureShimura.InvariantKernel.SubmoduleTransposeCondition :=
  PureShimura.SupportMonomialCondition_2.proj (subringInProof_46 o) (subringLie o) (allDataSubringCondition o) (subringSubringLie o) (subgroupZModLieTheor o) (ackBoundCardFactorial o) (uniformPoints_216 o) (haveITorsionPoints_4 o) (projSubring o)
theorem polynomialIdentitySubring_5 (o : AllData) : PureShimura.W.SubmoduleIsSaturatedCondition :=
  PureShimura.SupportMonomialCondition_2.polynomialIdentity_2 (subringInProof_46 o) (allDataSubringCondition o) (subringSubringLie o) (subgroupZModLieTheor o) (ackBoundCardFactorial o) (uniformPoints_216 o) (haveITorsionPoints_2 o) (projSubring_3 o)
theorem stdSubring (o : AllData) : PureShimura.FixedLocusForms.ForAllDataCondition_4 :=
  PureShimura.FixedLocusForms.Std.hasFDerivAtIdentity (subringInProof_46 o) (allDataSubringCondition o) (subringSubringLie o) (subgroupZModLieTheor o) (ackBoundCardFactorial o) (allData_12 o) (subringCondition_13 o) (forAllDataBijectiveIdentity_2 o) (cardFactorialCoefficientNorm_3 o) (polynomialIdentitySubring_5 o) (submoduleSystem_24 o)
theorem expCondition_13 (o : AllData) : PureShimura.FixedLocusForms.ExpCondition_17 :=
  forAllDataBijectiveIdentity o (stdSubring o) (allDataNhdsCondition o)
theorem subringExpCondition_2 (_o : AllData) : PureShimura.FixedLocusForms.NormedAddCommGroupNormedSpace :=
  PureShimura.FixedLocusForms.finiteDimensionalRankLtAleph0Iff
theorem subringExpCondition_3 (o : AllData) : PureShimura.FixedLocusForms.SpanForAllDataCondition :=
  PureShimura.FixedLocusForms.subringExpCondition (subringInProof_46 o) (dimCanonicalHeights o) (expCondition_13 o) (subringUniformPoints o) (subringExpCondition_2 o)
theorem subringCondition_19 (_o : AllData) : PureShimura.FixedLocusForms.DifferentiableContinuousCondition :=
  PureShimura.FixedLocusForms.circleMapInProof_2
theorem subringSubringLie_16 (o : AllData) : PureShimura.FixedLocusForms.LocMeasureCondition_3 :=
  PureShimura.FixedLocusForms.ModCastBetaReduceTheory.linearIndependentIdentity (subringInProof_46 o) (subringLie o) (lieLieTheor o) (subringConditionSubmoduleSystem o) (subringSubringLie_13 o) (subringCondition_12 o) (dimCanonicalHeights o) (forAllDataSubgroupZMod o) (subringUniformPoints o) (subringExpCondition_3 o) (subringCondition_19 o)
theorem factorialBoundSubring_2 (o : AllData) : PureShimura.FixedLocusForms.NumberFieldGeneralPositionCondition :=
  PureShimura.FixedLocusForms.ModCastBetaReduceTheory.factorialBound_4 (subringInProof_46 o) (subringLie o) (lieLieTheor o) (subringConditionSubmoduleSystem o) (dimCanonicalHeights o) (forAllDataSubgroupZMod o) (subringSubringLie_16 o)
theorem relValuationBound (_o : AllData) : PureShimura.W.MvPolynomialCardCondition :=
  PureShimura.W.LtPowSelfAddOneLeExpTheory.rel
theorem valuationBoundSubringCondition (o : AllData) : PureShimura.InvariantKernel.SubmonoidEndIntermediateField :=
  PureShimura.FixedLocusForms.ModCastBetaReduceTheory.valuationBound_6 (schemeSettingCoefficientNorm o) (lieLieTheor o) (numDenBinaryPolynomial_2 o) (subringCountDen o) (subringCountSubringCondition o) (subringCondition_14 o) (dimCanonicalHeights o) (forAllDataSubgroupZMod o) (factorialBoundSubring_2 o) (relValuationBound o)
theorem subringSubringCondition_7 (o : AllData) : PureShimura.FixedLocusForms.AddSubgroupFamCondition :=
  PureShimura.FixedLocusForms.Ab.evalIdentityGen (subgroupZModCardFactorial o) (subringSubringCondition_9 o) (cardFactorialNumDen o) (subringInProof_46 o) (numDenBinaryPolynomial_2 o) (subringCondition_13 o) (evalIdentitySubringCondition o) (maxNumCoefficientNorm o) (cardFactorialCoefficientNorm_5 o) (cardFactorialCoefficientNorm_2 o) (subringCount_2 o) (cardIdentitySubmoduleMatrix o) (valuationBoundSubringCondition o)
theorem frameSubmoduleSubgroupZMod (o : AllData) : PureShimura.FixedLocusForms.AddSubgroupLinearIndependent :=
  subgroupZModCardFactorial_2 o (subringSubringCondition_7 o) (factorialBoundSubring_2 o)
theorem frameSubmodule_2 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.InvariantKernel.ContainsSpecialLinearSpanCondition S :=
  PureShimura.InvariantKernel.onePoint_31.logDetEqMax (S := S) (powerSeriesCoefficientNorm o) (subgroupZMod_19 o) (subringLie o) (lieSubring o) (subgroupZMod_33 o) (subgroupZModSubmodule_2 o) (subgroupZModYPairCondition o) (subringSubringLie_10 o)
theorem subringLieLieTheor_2 (o : AllData) : PureShimura.AlgebraicCoordinates.MvPolynomialSubgroupCondition_22 :=
  PureShimura.AlgebraicCoordinates.SubmoduleMatrixCondition.totalDegreeEqAeval (powerSeriesCoefficientNorm o) (powerSeriesCoefficientNorm_2 o) (canonicalHeightsSubgroupZMod o) (subringLie o)
theorem lieTheor_2 (o : AllData) : PureShimura.AlgebraicCoordinates.CharZeroMvPolynomialCondition_3 :=
  PureShimura.AlgebraicCoordinates.IsBoundedIffSelfDvdAbsTheory.arithmeticEqMvPolynomial (subringInProof_46 o) (subringLie o)
theorem frameSubmodule (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.W.MvPolynomialAnalyticOnNhdCondition S :=
  subringLieLieTheor_2 o (allDataLieTheor o) (lieTheor_2 o) (subgroupZModSubgroup o) (yUCondition o) (subgroupZModSubgroup_2 o) S
theorem matrixLam_2 (_o : AllData) : PureShimura.AlgebraicCoordinates.YUConditionCondition_3 :=
  PureShimura.AlgebraicCoordinates.matrixInProof_25.lam
theorem matrixLamChart_3 (_o : AllData) : PureShimura.AlgebraicCoordinates.YUConditionCondition :=
  PureShimura.AlgebraicCoordinates.posFintypeCardLeFinrank
theorem matrixLamChart (o : AllData) : PureShimura.W.ElimIsHomogeneousCondition :=
  matrixLamChart_3 o (allDataLieTheor o)
theorem matrixLamChart_2 (o : AllData) : PureShimura.W.ProConditionRelativeInequalityAt :=
  matrixLam_2 o (allDataLieTheor o) (subringConditionAllData o) (matrixLamChart o)
theorem chartFrame (_o : AllData) : PureShimura.AlgebraicCoordinates.T2SpaceCondition_2 :=
  PureShimura.AlgebraicCoordinates.K.chartImpl
theorem lieTheorAllData (_o : AllData) : PureShimura.AlgebraicCoordinates.IdealMvPolynomialCondition_14 :=
  PureShimura.AlgebraicCoordinates.quotientInProof_2
theorem frameAllData (_o : AllData) : PureShimura.AlgebraicCoordinates.SubringCharZeroCondition :=
  PureShimura.AlgebraicCoordinates.isLocalHomeomorphOnInProof
theorem frameInProof_67 (_o : AllData) : PureShimura.AlgebraicCoordinates.IsOpenDifferentiableOnCondition_4 :=
  PureShimura.AlgebraicCoordinates.matrixFderiv_4
theorem chartFrameFrame (o : AllData) : PureShimura.AlgebraicCoordinates.ValuationSubringOverCondition_4 :=
  chartFrame o (subringSubgroupZMod o) (allDataLieTheor o) (subringConditionAllData o) (lieTheorAllData o) (frameAllData o) (frameInProof_67 o)
theorem subringSubringLie_11 (_o : AllData) : PureShimura.AlgebraicCoordinates.T2SpaceCondition :=
  PureShimura.AlgebraicCoordinates.H.X.conclusionInProof_10
theorem allDataTheore (_o : AllData) : PureShimura.AlgebraicCoordinates.CharZeroIsAlgClosedCondition_14 :=
  PureShimura.AlgebraicCoordinates.mulOneMapOne
theorem theoreAllData (o : AllData) : PureShimura.AlgebraicCoordinates.DifferentiableOnMetricCondition_3 :=
  PureShimura.AlgebraicCoordinates.IsBoundedIffSelfDvdAbsTheory.lieAddBound (subringInProof_46 o) (subringLie o)
theorem subgroupTower_2 (_o : AllData) : PureShimura.W.DifferentiableOnMetricCondition_2 :=
  PureShimura.W.ballHasDerivAt
theorem subgroupTower (o : AllData) : PureShimura.W.TendstoFilterCondition_2 :=
  PureShimura.LT.A.subgroupInProof.towerImpl (subgroupTower_2 o)
theorem theore (_o : AllData) : PureShimura.W.MvPolynomialVolumeCondition :=
  PureShimura.W.succVolume
theorem lieTheorSubgroupTower (_o : AllData) : PureShimura.W.MvPolynomialVolumeCondition_2 :=
  PureShimura.W.logTotalDegree
theorem lieTheorSubgroupTower_2 (o : AllData) : PureShimura.W.LamDetCondition :=
  subringSubringLie_11 o (subringSubgroupZMod o) (allDataLieTheor o) (subringConditionAllData o) (lieTheorAllData o) (allDataTheore o) (theoreAllData o) (lieTheor_2 o) (subgroupTower o) (theore o) (lieTheorSubgroupTower o) (subgroupTower_2 o) (chartFrameFrame o)
theorem finrankBoundSubring (_o : AllData) : PureShimura.AlgebraicCoordinates.YUConditionCondition_2 :=
  PureShimura.AlgebraicCoordinates.ValuationSubringOverCondition.finrankBound
theorem subringSubringCondition_4 (o : AllData) : PureShimura.W.MvPolynomialExpCondition :=
  finrankBoundSubring o (allDataLieTheor o) (matrixLamChart o)
theorem subringSubringCondition_6 (_o : AllData) : PureShimura.FixedLocusForms.DetSubMembershipCondition :=
  PureShimura.FixedLocusForms.SignMulSelfEqNatAbsSubsetConnectedTheory.existsInjectiveIdealSpan
theorem subringSubringCondition_3 (o : AllData) : PureShimura.FixedLocusForms.SubMembershipSubringCondition :=
  PureShimura.FixedLocusForms.MatrixPosDefCondition.redSubmodule (subringInProof_46 o) (subringSubringLie o) (subringCondition_13 o) (lieTheorSubring o) (canonicalHeightsMvPolynomial_2 o) (subringInProof_52 o) (subringInProof_88 o) (subringInProof_107 o) (subringInProof_87 o) (subringCondition_14 o) (subringSubringCondition_6 o)
theorem cardFactorialForAllData (o : AllData) : PureShimura.InvariantKernel.ForAllDataIdealCondition :=
  PureShimura.NumberFieldLamCondition.cardEqAlgebraMap (coneConditionMatrixCondition o) (cardFactorial_19 o) (subringSubringCondition_3 o)
theorem forAllDataConst (o : AllData) : PureShimura.FixedLocusForms.IsNoetherianRingSubmoduleCondition :=
  PureShimura.AlgebraicCoordinates.ForAllDataInProof.constInProof_6 (forAllData_17 o) (coneConditionMatrixCondition o)
theorem isAlgebraicSubring (o : AllData) : PureShimura.FixedLocusForms.EvalInlCondition :=
  PureShimura.FixedLocusForms.MatrixPosDefCondition.isAlgebraicInProof_9 (subringInProof_46 o) (subringSubringLie o) (subringCondition_13 o) (lieTheorSubring o) (canonicalHeightsMvPolynomial_2 o) (subringInProof_52 o) (subringInProof_88 o) (subringInProof_107 o) (subringInProof_87 o) (subringCondition_14 o) (subringSubringCondition_6 o)
theorem frameSubmodule_3 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.AlgebraicCoordinates.EtaleCoordinatesCondition S :=
  submoduleSubringLie o S (allDataLieTheor o) (supIdentityLieTheor o) (forAllDataSubgroupZMod o) (frameSubmoduleSubgroupZMod o) (frameSubmodule_2 o S) (frameSubmodule o S) (matrixLamChart_2 o) (chartFrameFrame o) (lieTheorSubgroupTower_2 o) (subringSubringCondition_4 o) (cardFactorialForAllData o) (forAllDataConst o) (isAlgebraicSubring o)
theorem frameSubmodule_4 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.InvariantKernel.EtaleCoordinatesCondition S :=
  PureShimura.AlgebraicCoordinates.t2SpaceInProof_2 (S := S) (frameSubmodule_3 o S)
theorem frameSubmoduleSubring (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.CardConditionLogCondition S :=
  (subringLieMvPolynomial o S (mvPolynomialSubringLie_2 o) (mvPolynomialSubringLie o) (engelBoundSubmoduleSubmodule_3 o) (frameSubmodule_4 o S)).2
theorem subringCanonicalHeights (_o : AllData) : PureShimura.W.RangeFinrankCondition :=
  PureShimura.W.ConsInjectiveIffLinearIndependentTheory.hzkImpl
theorem subringCanonicalHeights_4 (o : AllData) : PureShimura.SpecialClosureComplexity.SubmoduleCompletionBaseCondition :=
  PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition.matrixOfReal (subringInProof_46 o) (subringLie o)
theorem subringLieFinsuppLapply (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.PlaceGenusCondition S :=
  subringCanonicalHeights_13 o S (inlGtSubringCount o S) (subringLie_7 o) (frameSubmoduleSubring o S) (subringCanonicalHeights o) (subringCanonicalHeights_4 o)
theorem finsuppLapplySubring (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.SubmoduleConditionCondition_43 S :=
  PureShimura.SpecialClosureComplexity.RankOneToCountableTheory.finsuppLapply_3 (S := S) (subringInProof_46 o) (subringLie o) (subringSubgroupZMod o) (submoduleMatrixCanonicalHeights o) (subgroupInProof_33 o) (binaryPolynomial_2 o)
theorem submoduleConditionFullCondition (_o : AllData) : PureShimura.SpecialClosureComplexity.SubmoduleConditionSubmoduleCondition_3 :=
  PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings.gamMatrix
theorem submoduleConditionFullCondition_2 (_o : AllData) : PureShimura.SpecialClosureComplexity.SubmoduleSpanCondition_20 :=
  PureShimura.SpecialClosureComplexity.ofInjectiveAbsLe
theorem submoduleCondition_34 (_o : AllData) : PureShimura.SpecialClosureComplexity.ValuationSubringCondition_2 :=
  PureShimura.SpecialClosureComplexity.vMembership_19
theorem fullConditionFullCondition_6 (_o : AllData) : PureShimura.SpecialClosureComplexity.ContainsSpecialLinearSubmodule_2 :=
  PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition.subgroupZModEqSingle
theorem fullCondition_16 (_o : AllData) : PureShimura.GaloisRepresentations.CharZeroIsAlgClosedCondition_35 :=
  PureShimura.GaloisRepresentations.B1Impl.valuationSubringInjective
theorem submoduleCondition_56 (o : AllData) : PureShimura.SpecialClosureComplexity.SubmoduleCondition_27 :=
  PureShimura.SpecialClosureComplexity.NeZeroOfFiniteExistsIsGreatestOfTheory.traceIdentity_5 (powerSeriesCoefficientNorm o) (canonicalHeights_7 o) (lieLieTheor o) (lieHcMin o) (lieTheorSubring o) (findLie o) (fullConditionFullCondition_6 o) (fullCondition_20 o) (fullCondition_16 o)
theorem valuationBound_135 (_o : AllData) : PureShimura.AdicIndexBounds.PolynomialIsIntegralCondition :=
  PureShimura.AdicIndexBounds.posOfNeZeroAbsurd
theorem valuationBound_148 (_o : AllData) : PureShimura.AdicIndexBounds.IntermediateFieldIsAlgClosed :=
  PureShimura.AdicIndexBounds.expAevalIdentity.valuationBound_5
theorem submoduleConditionSubmodule_3 (o : AllData) : PureShimura.AdicIndexBounds.NumberFieldSubringCondition_2 :=
  PureShimura.AdicIndexBounds.WeilRestrictionEmbeddings.topInProof_19 (allDataHcomapRange o)
theorem submoduleConditionSubmodule_2 (_o : AllData) : PureShimura.AdicIndexBounds.PtsMatrixCondition :=
  PureShimura.AdicIndexBounds.existsIsTranscendenceBasisSuperset_2
theorem submoduleConditionSubmodule (_o : AllData) : PureShimura.AdicIndexBounds.SubsemiringDepAevalIffCondition :=
  PureShimura.AdicIndexBounds.NormNatCastEqOneIffPadicTheory.rankOfIsUnitIsUnit
theorem submoduleCondition_63 (o : AllData) : PureShimura.SpecialClosureComplexity.SubmoduleCondition_36 :=
  submoduleConditionFullCondition o (submoduleConditionFullCondition_2 o) (submoduleCondition_34 o) (submoduleCondition_56 o) (valuationBound_135 o) (valuationBound_148 o) (submoduleConditionSubmodule_3 o) (submoduleConditionSubmodule_2 o) (submoduleConditionSubmodule o)
theorem subringSubringLie_6 (o : AllData) : PureShimura.SpecialClosureComplexity.SubmoduleSubMembershipCondition :=
  PureShimura.SpecialClosureComplexity.RankOneInvMulEqIffEqMulTheory.isLocalRingIffValuation (lieInProof_11 o) (lieInProof_10 o) (submoduleConditionSubmodule o) (allDataSubringCondition o) (subringInProof_46 o) (subringInProof_52 o) (canonicalHeights_7 o)
theorem submoduleMatrixElim (_o : AllData) : PureShimura.SpecialClosureComplexity.IdealMvPolynomialCondition_37 :=
  PureShimura.SpecialClosureComplexity.idealMvPowerSeries_3.isPrimeLeSupLeft
theorem allData_6 (o : AllData) : PureShimura.SpecialClosureComplexity.CutOutInWeightRowCondition :=
  PureShimura.SpecialClosureComplexity.MulLtMulOfLtOfLeAscFactorialEqTheory.cardMemIdeal (submoduleMatrix_29 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (submoduleMatrixElim o)
theorem elimFrameSubmodule (o : AllData) : PureShimura.SpecialClosureComplexity.subalgebraInProof_28 :=
  Nonempty.elim (subgroupSubalgebraSubring o) fun S => finsuppLapplySubring o S (frameSubmodule_4 o S) (submoduleCondition_63 o) (subringSubringLie_6 o) (allData_6 o)
theorem allDataReplaceMatrix (_o : AllData) : PureShimura.PowerSeriesExpansions.MatrixConditionSubringCondition :=
  PureShimura.PowerSeriesExpansions.powGtAddGt
theorem replaceMatrixAllData (o : AllData) : PureShimura.PowerSeriesExpansions.SubmoduleMatrixCondition_7 :=
  PureShimura.PowerSeriesExpansions.M.replaceMatrix_2 (subringLieBallEval o)
theorem allDataValuationIdentity (_o : AllData) : PureShimura.PowerSeriesExpansions.MvPowerSeriesDegreeCondition :=
  PureShimura.PowerSeriesExpansions.MvPowerSeriesSliceCondition.mvPowerSeriesDegree
theorem valuationIdentityAllData (_o : AllData) : PureShimura.PowerSeriesExpansions.SubmoduleMvPowerSeriesCondition :=
  PureShimura.PowerSeriesExpansions.MvPowerSeriesSliceCondition.valuationIdentityForAllData
theorem valuationIdentity_228 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PowerSeriesExpansions.ContainsSpecialLinearCardCondition_5 S :=
  affineHeightLieTheor o S (subringLieFinsuppLapply o S) (elimFrameSubmodule o) (aevalIdentitySubalgebra_2 o) (subringLieBallEval o) (lieTheorProdIdentity o) (subalgebraLieTheor_2 o) (lieTheorSel o) (allDataReplaceMatrix o) (replaceMatrixAllData o) (allDataValuationIdentity o) (valuationIdentityAllData o)
theorem valuationIdentitySubgroupCondition (_o : AllData) : PureShimura.PowerSeriesExpansions.NumberFieldValuationSubringCondition :=
  PureShimura.PowerSeriesExpansions.valuationIdentity_10
theorem subgroupConditionSubalgebra (_o : AllData) : PureShimura.PowerSeriesExpansions.FiniteDimensionalNumberField_2 :=
  PureShimura.PowerSeriesExpansions.addGtAevalIdentity
theorem subgroupCondition_10 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PadicFrobenius.SubgroupCondition_2 S :=
  subalgebraValuation_2 o S (topInProof_34 o) (subalgebraInProof_61 o) (idealSpanIdealIdentity o) (submoduleSubfieldNat o) (starIdentitySubalgebra o) (polynomialIdentityIdealSpan o) (submoduleSubalgebra_8 o) (selGrpYUCondition o) (valuationSubalgebra o) (subalgebraLieTheor_2 o) (selSubgroupZMod o S) (valuationIdentity_228 o S) (valuationIdentitySubgroupCondition o) (subgroupConditionSubalgebra o)
theorem factorialSubgroupZMod (o : AllData) : PureShimura.PowerSeriesExpansions.YUConditionCondition_4 :=
  PureShimura.PowerSeriesExpansions.adjoinFiniteDimensional.factorialInProof_109 (allDataHcomapRange o) (powerSeriesCoefficientNorm o) (lieHcMin_3 o) (subgroupZMod_19 o) (subringInProof_46 o) (subgroupZMod_20 o) (allDataLieTheor o) (mvPolynomialSubringLie o)
theorem frameSubmoduleSubmoduleLie (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PadicFrobenius.AffineHeightSubfieldCondition S :=
  factorialSubgroupZMod o S (frameSubmodule_4 o S) (submoduleLie o) (yUCondition o) (valuationSubalgebra o) (uniformPointsSubring o)
theorem continuousMatrixSubalgebra_2 (_o : AllData) : PureShimura.PowerSeriesExpansions.SubalgebraFConditionCondition :=
  PureShimura.PowerSeriesExpansions.Q.addBoundSel
theorem continuousMatrixSubalgebra (_o : AllData) : PureShimura.PowerSeriesExpansions.PrimeSubgroupZModCondition_4 :=
  PureShimura.PowerSeriesExpansions.ptsConnectedComponentInSubset
theorem continuousMatrixSubalgebra_3 (o : AllData) : PureShimura.PowerSeriesExpansions.SubgroupZModCondition_5 :=
  PureShimura.PowerSeriesExpansions.TrdegOverCondition.continuousMatrix (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (subalgebraInProof_80 o) (idealSpanIdealIdentity o) (polynomialIdentityIdealSpan o) (continuousMatrixSubalgebra o) (subalgebraMatrix_16 o) (submoduleSubalgebraMatrix o) (aIdentitySubalgebra o)
theorem subalgebraMvPolynomial_9 (o : AllData) : PureShimura.PowerSeriesExpansions.FConditionSubalgebraCondition :=
  PureShimura.PowerSeriesExpansions.TrdegOverCondition.matrixIdentityEqToP (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (starIdentitySubalgebra o) (subalgebraInProof_80 o) (idealSpanIdealIdentity o) (polynomialIdentityIdealSpan o) (lieTheorSubring o) (findFindLie o) (lieLieTheor o) (mvPolynomialInProof_164 o)
theorem subalgebraFCondition (o : AllData) : PureShimura.PowerSeriesExpansions.CardConditionSubmonoidEndCondition_2 :=
  PureShimura.PowerSeriesExpansions.T.sumBoundExistsPowLtOfLtOne (idealSpanIdealIdentity_2 o) (idealIdentitySubmodule_2 o) (idealIdentitySubmodule o) (starIdentitySubalgebra o) (subalgebraInProof_80 o) (idealSpanIdealIdentity o) (polynomialIdentityIdealSpan o) (subringLieBallEval o)
theorem fConditionSubmoduleSubalgebra (_o : AllData) : PureShimura.PowerSeriesExpansions.NontriviallyNormedFieldComplete :=
  PureShimura.PowerSeriesExpansions.oneLtCast
theorem fCondition (o : AllData) : PureShimura.PowerSeriesExpansions.FCondition :=
  subalgebraMvPolynomial_9 o (mulMembershipSubalgebra o) (submoduleSubalgebraMatrix o) (submoduleSubalgebra_8 o) (idealIdentitySubmodule o) (subringLieBallEval o) (lieTheorProdIdentity o) (uniformPointsSubring o) (subalgebraInProof_161 o) (aIdentitySubalgebra o) (subalgebraSubringSubmodule_3 o) (subalgebraFCondition o) (fConditionSubmoduleSubalgebra o) (selSubgroupZMod_2 o)
theorem subalgebraFCondition_2 (o : AllData) : PureShimura.PowerSeriesExpansions.NumberFieldMvPolynomialCondition_2 :=
  PureShimura.ChevalleyGroups.oneLtValuation (idealSpanIdealIdentity o) (subalgebraInProof_158 o)
theorem subalgebraFCondition_3 (o : AllData) : PureShimura.PadicFrobenius.GeneralPositionSubmoduleCondition :=
  continuousMatrixSubalgebra_2 o (subalgebraInProof_61 o) (aIdentitySubalgebra o) (lieTheorSel o) (continuousMatrixSubalgebra_3 o) (fCondition o) (subalgebraFCondition_2 o)
theorem torsionPointsSubalgebra (_o : AllData) : PureShimura.PadicFrobenius.ElimInrFrameCondition :=
  PureShimura.NumberFieldLamCondition.torsionPoints_19
theorem subalgebraSubalgebraMatrix (o : AllData) : PureShimura.PadicFrobenius.CharZeroLieCondition :=
  PureShimura.PadicFrobenius.B.addBoundZMod (subalgebraInProof_55 o)
theorem subalgebraMatrixSubalgebra_5 (o : AllData) : PureShimura.PadicFrobenius.leRflLtPowSelf :=
  PureShimura.PadicFrobenius.A.tendstoGtCoeff (mulMembershipSubalgebra o) (subalgebraMatrix_16 o) (vIdentitySubalgebra o) (torsionPointsSubalgebra o) (subalgebraSubalgebraMatrix o) (subgroupZModFullCondition o) (subgroupZModSubmodule o) (subalgebraInProof_55 o)
theorem smallSubalgebraMatrix (o : AllData) : PureShimura.PadicFrobenius.CoprimeMatrixCondition_5 :=
  PureShimura.PadicFrobenius.A.small (mulMembershipSubalgebra o) (subalgebraMatrix_16 o) (logPosSubalgebra o) (submoduleSubalgebraMatrix o) (vIdentitySubalgebra o) (subalgebraInProof_55 o) (hcoordEach_3 o) (forAllData_3 o) (valuationBound_50 o) (fun _ => (topLie_6 o))
theorem valuationIffSubalgebra_2 (o : AllData) : PureShimura.PadicFrobenius.MvPolynomialSubgroupCondition_10 :=
  PureShimura.PadicFrobenius.B.valuationIff_2 (subalgebraInProof_137 o) (subalgebraInProof_55 o)
theorem subalgebraMatrixSubalgebra_3 (o : AllData) : PureShimura.PadicFrobenius.SubringRelativeInequalityAtCondition :=
  PureShimura.PadicFrobenius.hMap_11.selGrpGrp (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o) (mvPolynomialHcMin o) (hcMinCoefficientNorm o) (mulMembershipSubalgebra o) (polynomialIdentityIdealSpan o) (submoduleSubalgebraMatrix o) (idealSpanIdealIdentity o) (subalgebraMatrix_11 o) (subalgebraMatrix_16 o) (subgroupZModSubmodule o) (vIdentitySubalgebra o)
theorem subalgebraValuationCore (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.PadicFrobenius.BoxSubmoduleCondition S :=
  subalgebraValuation o S (coreInProof_88 o S) (subgroupCondition_10 o S) (frameSubmoduleSubmoduleLie o S) (subalgebraFCondition_3 o) (subalgebraMatrixSubalgebra_5 o) (smallSubalgebraMatrix o) (valuationIffSubalgebra_2 o) (subalgebraMatrixSubalgebra_3 o)
theorem subringOverSpec (_o : AllData) : PureShimura.Z.AlgebraicNumbersEvalCondition :=
  PureShimura.Z.A.algebraicNumbersRange
theorem subringOverSpec_2 (o : AllData) : PureShimura.Z.FiniteDimensionalFinrankCondition :=
  PureShimura.Z.subringInProof.overSpec (subgroupZModYPairCondition o) (subgroupZModSubmodule_2 o)
theorem subringSubMembership_2 (o : AllData) : PureShimura.Z.SubringSubCondition :=
  PureShimura.Z.subringInProof.subMembership (subringInProof_46 o) (subringLie o) (powerSeriesCoefficientNorm o) (subringOverSpec o) (subringOverSpec_2 o)
theorem torAdjoinMembership_2 (o : AllData) : PureShimura.H.TorsionPointsIsOfFinAddOrder :=
  PureShimura.H.MaxStepsIsLeTheory.tor (allDataHcomapRange o)
theorem binaryPolynomial_8 (_o : AllData) : PureShimura.BinaryPolynomialImpl.NumberFieldValuationSubringCondition :=
  PureShimura.BinaryPolynomialImpl.binaryPolynomial_4
theorem subalgebraInProof_248 (_o : AllData) : PureShimura.SpecialPointFrobenius.PrimeNatDegreeCondition_2 :=
  PureShimura.SpecialPointFrobenius.SubgroupMatRangeMatData.types
theorem matrixMvPolynomial_24 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.MulFinTwoEtaFinTwoTheory.SubalgebraSubmoduleCondition S :=
  PureShimura.PadicPlaces.ForAllDataInProof.htlImpl (S := S) (allDataHcomapRange o) (powerSeriesCoefficientNorm o) (submoduleCoefficientNorm_2 o) (yUCondition o) (subgroupZModSubmodule o) (lieLieTheor o) (lieCanonicalHeights_2 o) (subgroupZModHscalar o) (subgroupZMod_14 o) (subgroupZModModel o) (subgroupZMod_21 o) (subgroupZMod_43 o) (subgroupZMod_31 o) (subgroupZModSubmodule_2 o) (subgroupZModTypCondition o) (subgroupZMod_30 o) (subgroupZMod_23 o) (subringSubMembership_2 o) (subringInProof_46 o) (subringLie o) (torAdjoinMembership_2 o) (subalgebraInProof_117 o) (lieInProof_11 o) (liePtsCondition o) (topInProof_50 o) (topInProof_35 o) (topInProof_51 o) (binaryPolynomial_8 o) (idealSpanIdealIdentity o) (envRecSubalgebra_3 o) (subalgebraInProof_89 o) (subalgebraInProof_107 o) (subalgebraInProof_62 o) (subalgebraInProof_55 o) (subalgebraInProof_94 o) (subalgebraInProof_248 o) (matrixElim_8 o S) (subalgebraInProof_124 o S) (coreSubalgebra o S)
theorem subgroupZModLie (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.MulFinTwoEtaFinTwoTheory.TopPrimeCondition_2 S :=
  PureShimura.MulFinTwoEtaFinTwoTheory.mvPolynomialIffMatrix (S := S) (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (subgroupZMod_25 o) (subgroupZModSubmodule o)
theorem subgroupZModLie_2 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.NumberFieldPrimeCondition S :=
  PureShimura.IsLeastCondition.hasDerivAtEqEta (S := S) (powerSeriesCoefficientNorm o) (subgroupZMod_29 o) (subgroupZModEvalIff_2 o) (subgroupZModModel o) (subgroupZMod_32 o) (lieInProof_11 o) (lieInProof_10 o) (subringInProof_46 o) (subringLie o) (lieSubringLie o) (lieLieTheor o) (lieHcMin o) (lieHcMin_3 o) (subgroupZMod_19 o) (canonicalHeightsSubgroupZMod o) (lieSubring o) (subgroupZMod_24 o) (subgroupZMod_33 o) (subringInProof_52 o) (subringSubringSubmodule o) (mvPolynomialInProof_79 o) (mvPolynomialInProof_68 o) (subgroupZModSubmodule_2 o) (subgroupZModYPairCondition o) (mvPolynomialInProof_48 o) (canonicalHeights_7 o) (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (subgroupZMod_14 o) (mvPolynomialInProof_66 o) (mvPolynomialCanonicalHeights o) (uniformBoundsSubringLie o) (submoduleMatrixCanonicalHeights o) (subgroupZModSubgroup o) (yUCondition o) (subgroupZModSubmodule o) (subgroupZModSubgroup_2 o) (forAllDataSubring_2 o) (submoduleLie o) (subgroupZMod_22 o) (subgroupZMod_30 o) (subgroupZMod_48 o) (subgroupZMod_61 o) (subgroupZMod_42 o) (subringFullCondition o) (subgroupZMod_31 o) (subgroupZModHscalar o) (subringSubgroupZMod o) (canonicalHeightsMvPolynomial o) (lieTheor o) (allDataHcomapRange o) (subringInProof_196 o) (submoduleMatrixCoefficientNorm o) (binaryPolynomialSubmoduleMatrix o) (lieLieTheor_3 o) (lieTheorSubring_2 o) (subgroupZMod_17 o) (subgroupZModTypCondition o)
theorem submoduleInProof_618 (_o : AllData) : PureShimura.InvariantKernel.submoduleInProof_11 :=
  PureShimura.InvariantKernel.IsPrincipalLocalizationTheory.mvPowerSeriesDvdDiagonal
theorem squarefreeConditionAlgebIdentity (o : AllData) : PureShimura.NumberFieldDifferentiableOnCondition :=
  GivenLeafTheory.valuationSubringValuation (theorTheorTop o)
theorem squarefreeConditionAlgebIdentity_2 (_o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.E.SubalgebraNumberFieldCondition S :=
  PureShimura.E.SquarefreeCondition.baseThreePos_4 (S := S)
theorem squarefreeConditionAlgebIdentity_3 (_o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.E.SubMembershipValuationCondition S :=
  PureShimura.E.SquarefreeCondition.algebIdentity (S := S)
theorem idealMembershipFullCondition (_o : AllData) : PureShimura.E.StdSingleCondition :=
  PureShimura.E.ContinuousOnPiNormIntLeOneTheory.idealMembership_2
theorem fullConditionElim (o : AllData) : PureShimura.E.ContinuousUncurryCondition :=
  PureShimura.E.IsRegularIsAdicCompleteCondition.rankLeMinpoly (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o)
theorem fullCondition_46 (o : AllData) : PureShimura.GaloisRepresentations.A.ValuationPrimesCenCondition :=
  Nonempty.elim (subgroupSubalgebraSubring o) fun S => PureShimura.GaloisRepresentations.A.maxMem (S := S) (subringSubgroupZMod o) (mvPolynomialCanonicalHeights o) (uniformBoundsSubringLie o) (submoduleMatrixCanonicalHeights o) (lieCanonicalHeights_2 o) (lieHcMin o) (canonicalHeightsMvPolynomial_4 o) (canonicalHeightsMvPolynomial o) (mvPolynomialInProof_48 o) (subgroupZMod_46 o) (canonicalHeightsSubgroupZMod o) (subgroupZMod_57 o)
theorem fullConditionOutPrime (o : AllData) : PureShimura.SpecialClosureComplexity.PrimeValuationPrimesCondition :=
  PureShimura.GaloisRepresentations.A.outPrime_23 (lieLieTheor o) (lieCanonicalHeights_2 o) (fullCondition_46 o) (schemeSettingHcHbase o) (schemeSettingCoefficientNorm o)
theorem extInProof_109 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.Ext S :=
  ⟨⟨(liePtsCondition o), ⟨(lieInProof_52 o), ⟨(lieInProof_48 o), ⟨(lieInProof_104 o), ⟨(lieInProof_122 o), ⟨(lieTop o), (topCoefficientNorm_2 o)⟩⟩⟩⟩⟩⟩, ⟨(topCoefficientNorm_4 o), ⟨(topTop_3 o S), ⟨(topSubgroupZMod o S), (topInProof_36 o)⟩⟩⟩, ⟨(envRecSubalgebra_3 o), ⟨(coreSubalgebra o S), ⟨(subalgebraValuationCore o S), ⟨(matrixMvPolynomial_24 o S), ⟨(subgroupZModLie o S), (subgroupZModLie_2 o S)⟩⟩⟩⟩⟩, ⟨(frameSubmodule_4 o S), ⟨(supIdentityLieTheor o), ⟨(submoduleInProof_618 o), (mvPolynomialSubringLie_2 o)⟩⟩⟩, ⟨(squarefreeConditionAlgebIdentity o), ⟨(topLie_6 o), ⟨(squarefreeConditionAlgebIdentity_2 o S), ⟨(squarefreeConditionAlgebIdentity_3 o S), ⟨(idealMembershipFullCondition o), ⟨(fullConditionElim o), ⟨(derivationCondition_4 o), (fullConditionOutPrime o)⟩⟩⟩⟩⟩⟩⟩⟩
theorem subringLieSubmoduleCondition (_o : AllData) : PureShimura.MonodromyFramework.AddSubgroupCardCondition :=
  PureShimura.MonodromyFramework.hconnKeyDenSym
theorem subringLieSubmoduleCondition_2 (o : AllData) : PureShimura.H.EqZeroOfAbsDerivLeMulAbsSelfOfEqTheory.BaseConditionClosedCondition :=
  PureShimura.H.EqZeroOfAbsDerivLeMulAbsSelfOfEqTheory.subringMatrix_10 (idealConditionIdealCondition o) (submoduleMatrixIdealCondition_5 o) (hImageDisjoint_2 o) (subgroupSubringSubring o) (subringLie o) (lieSubringLie o) (allDataKeyHconn_2 o) (subringLieSubmoduleCondition o) (allDataKeyHconn_3 o) (allDataKeyHconn o) (submoduleCondition_17 o) (uniformBounds_32 o)
theorem lieLie (o : AllData) : PureShimura.Z.CardAlgOfSizeCondition :=
  PureShimura.Z.subringInProof.mvPolynomialEqT (lieSubringLie o) (denSymAllData o)
theorem forAllDataSubmoduleMatrix_2 (_o : AllData) : PureShimura.Z.IdealMvPolynomialCondition_28 :=
  PureShimura.Z.A.analyticAtConstOfForall
theorem forAllDataSubmoduleMatrix (_o : AllData) : PureShimura.InvariantKernel.CharZeroIsNilpotentCondition :=
  PureShimura.InvariantKernel.M.isNilpotentExpIdentity
theorem forAllData_13 (o : AllData) : PureShimura.SpecialClosureComplexity.ForAllDataInProof.PostCarrier :=
  ⟨(allDataHcomapRange o), ⟨(powerSeriesCoefficientNorm o), ⟨(submoduleMatrix_29 o), ⟨(submoduleMatrix_34 o), ⟨(submoduleMatrixHselfUnfold_2 o), ⟨(subgroupInProof_33 o), ⟨(submoduleMatrixHselfUnfold o), ⟨(binaryPolynomial_2 o), ⟨(schemeSettingHcHbase o), ⟨(coefficientNormInProof_6 o), ⟨(schemeSettingCoefficientNorm o), ⟨(valuationBound_50 o), ⟨(forAllData_3 o), ⟨(hcoordEach_3 o), ⟨(lieMatrixCondition_2 o), ⟨(lieTheorSubring o), ⟨(subringCount o), ⟨(findLie o), ⟨(subringSubgroupZMod o), ⟨(mvPolynomialCanonicalHeights o), ⟨(submoduleMatrixCanonicalHeights o), ⟨(uniformBoundsSubringLie o), ⟨(yUCondition o), ⟨(subgroupZModSubmodule o), ⟨(canonicalHeights_7 o), ⟨(lieLieTheor o), ⟨(lieLieTheor_2 o), ⟨(lieCanonicalHeights_2 o), ⟨(lieHcMin o), ⟨(lieHcMin_3 o), ⟨(canonicalHeightsSubgroupZMod o), ⟨(subgroupZMod_19 o), ⟨(findFindLie o), ⟨(canonicalHeightsMvPolynomial_2 o), ⟨(canonicalHeightsMvPolynomial o), ⟨(canonicalHeightsMvPolynomial_4 o), ⟨(lieInProof_11 o), ⟨(lieInProof_10 o), ⟨(lieTheor o), ⟨(lieLieTheor_3 o), ⟨(lieTheorSubring_2 o), ⟨(subringInProof_46 o), ⟨(subringInProof_52 o), ⟨(subringInProof_87 o), ⟨(subringInProof_137 o), ⟨(subringInProof_107 o), ⟨(subringLie o), ⟨(lieSubringLie o), ⟨(lieSubring o), ⟨(mvPolynomialInProof_68 o), ⟨(mvPolynomialInProof_48 o), ⟨(mvPolynomialInProof_231 o), ⟨(lieSubringLie_2 o), ⟨(canonicalHeights_46 o), ⟨(subgroupZModHscalar o), ⟨(subgroupZModModel o), ⟨(subgroupZMod_21 o), ⟨(subgroupZMod_37 o), ⟨(subgroupZMod_46 o), ⟨(subgroupZMod_31 o), ⟨(subgroupZModTypCondition o), ⟨(subgroupZModSubmodule_2 o), ⟨(subgroupZModYPairCondition o), ⟨(subgroupZMod_14 o), ⟨(subgroupZModMatrixCondition o), ⟨(subgroupZMod_59 o), ⟨(subgroupZMod_41 o), ⟨(subgroupZMod_61 o), ⟨(subgroupZMod_40 o), ⟨(subgroupZMod_35 o), ⟨(subgroupZMod_23 o), ⟨(subgroupZMod_25 o), ⟨(subgroupZMod_32 o), ⟨(subgroupZMod_24 o), ⟨(subgroupZMod_33 o), ⟨(subalgebraInProof_164 o), ⟨(forAllDataSubring o), ⟨(subringLieSubmoduleCondition_2 o), ⟨(forAllDataLow o), ⟨(lieLie o), ⟨(forAllDataSubmoduleMatrix_2 o), ⟨(subringInProof_100 o), ⟨(topLie_5 o), ⟨(subringCanonicalHeights o), ⟨(allDataSubringCondition o), ⟨(subringSubringLie o), ⟨(ackBoundCardFactorial o), ⟨(matrixCondition_73 o), ⟨(uniformPoints_216 o), (forAllDataSubmoduleMatrix o)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem matrixMvPolynomial_23 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.SubalgebraPrimeCondition_2 S :=
  ((PureShimura.SpecialClosureComplexity.ForAllDataInProof.all (S := S) (forAllData_13 o) (frameSubmodule_3 o S) (extInProof_109 o S)).2).1
theorem extCondition_3 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.ExtCondition_3 S :=
  PureShimura.SpecialClosureComplexity.R.keyIntegralBound (S := S) (lieLieTheor o) (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (lieHcMin_3 o) (lieMatrixCondition_2 o)
theorem subgroupZModCanonicalHeights (o : AllData) : PureShimura.SpecialClosureComplexity.AevalIdentitySubmoduleSubmodule :=
  Nonempty.elim (subgroupSubalgebraSubring o) fun S => extCondition_3 o S (extInProof_109 o S)
theorem canonicalHeightsFindLie_2 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.TopCondition_3 S :=
  PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory.etaleLamBase (S := S) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin o) (lieTheorSubring o) (findLie o) (subgroupZModMatrixCondition o) (mvPolynomialInProof_48 o)
theorem subringCanonicalHeights_17 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.TopSubalgebraCondition_2 S :=
  PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory.supIdentityPowBound (S := S) (subringInProof_46 o) (subringInProof_52 o) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieHcMin o) (lieTheorSubring o) (findLie o)
theorem subringSubringLie_5 (o : AllData) : PureShimura.SpecialClosureComplexity.SpanBoundMvPolynomialCondition :=
  PureShimura.SpecialClosureComplexity.MulLtMulOfLtOfLeAscFactorialEqTheory.add (submoduleMatrix_29 o) (submoduleMatrixHselfUnfold o)
theorem subringSubringLie_2 (_o : AllData) : PureShimura.SpecialClosureComplexity.BinaryPolynomialIsAlgClosedCondition :=
  PureShimura.SpecialClosureComplexity.idealMvPowerSeries_3.asIdealEqP
theorem subringSubringLie_4 (o : AllData) : PureShimura.SpecialClosureComplexity.BallAlgebraicIndependentCondition :=
  PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition.algebraicIndependentGt (subringSubgroupZMod o) (submoduleMatrixCanonicalHeights o) (submoduleMatrix_34 o) (submoduleMatrixHselfUnfold_2 o) (submoduleMatrixHselfUnfold o) (lieLieTheor o)
theorem subringSubringLie_7 (o : AllData) : PureShimura.SpecialClosureComplexity.MatrixDepGtCondition :=
  PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition.toRingEquivIdentity (subringInProof_46 o) (subringLie o) (allData_6 o) (subringSubringLie_5 o) (subringSubringLie_2 o) (subringSubringLie_4 o) (subringSubgroupZMod o) (submoduleMatrixCanonicalHeights o) (lieLieTheor o) (subgroupInProof_33 o) (binaryPolynomial_2 o)
theorem subringCanonicalHeights_2 (o : AllData) : PureShimura.SpecialClosureComplexity.BaseVarSubMembershipCondition :=
  PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition.traceMemSpan (subringInProof_46 o) (subringLie o) (lieSubringLie o) (subringInProof_87 o) (subringInProof_137 o) (subringInProof_107 o) (lieTheorSubring o) (subringSubgroupZMod o) (submoduleMatrixCanonicalHeights o) (lieLieTheor o) (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (canonicalHeightsSubgroupZMod o) (canonicalHeightsMvPolynomial_2 o) (canonicalHeightsMvPolynomial o) (canonicalHeightsMvPolynomial_4 o) (subgroupZMod_61 o) (submoduleMatrixHselfUnfold_2 o) (lieLie o) (forAllDataSubmoduleMatrix_2 o) (subringInProof_100 o) (subringSubringLie_2 o) (subringSubringLie_4 o)
theorem elimFrameSubmodule_2 (o : AllData) : PureShimura.SpecialClosureComplexity.ContainsSpecialLinearAlgCondition :=
  Nonempty.elim (subgroupSubalgebraSubring o) fun S => subringCanonicalHeights_17 o S (frameSubmodule_4 o S) (fullConditionFullCondition_6 o) (frameInProof_69 o) (subringSubringLie_7 o) (subringCanonicalHeights_2 o)
theorem canonicalHeightsMvPolynomial_5 (o : AllData) : PureShimura.SpecialClosureComplexity.CoprimeSubalgebraConditionCondition :=
  PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory.valuationEqMinpoly (lieTheor o) (lieLieTheor_3 o) (lieTheorSubring_2 o) (lieLieTheor o) (lieSubringLie_2 o) (lieSubringLie o)
theorem lowCanonicalHeights (_o : AllData) : PureShimura.SpecialClosureComplexity.SubringSubCondition_3 :=
  PureShimura.SpecialClosureComplexity.expAevalIdentity.low
theorem canonicalHeightsSubgroupZMod_13 (_o : AllData) : PureShimura.SpecialClosureComplexity.IntermediateFieldFiniteDimensional_8 :=
  PureShimura.SpecialClosureComplexity.expAevalIdentity.constantZeroNumberField
theorem canonicalHeightsSubgroupZMod_11 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.SubringSubgroupCondition S :=
  PureShimura.SpecialClosureComplexity.MaxStepsIsLeTheory.addBoundSup (S := S) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (lieHcMin o) (canonicalHeightsSubgroupZMod o) (subgroupZModModel o) (subgroupZMod_46 o) (subgroupZMod_31 o) (subgroupZMod_25 o) (lieTheorSubring o) (findLie o) (subgroupZMod_14 o) (subgroupZModMatrixCondition o) (subgroupZMod_59 o) (subgroupZMod_37 o) (subgroupZModSubmodule_2 o) (subgroupZMod_41 o) (subgroupZMod_23 o)
theorem frameSubgroupZMod (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.SubalgebraValuationPrimesCondition S :=
  canonicalHeightsFindLie_2 o S (elimFrameSubmodule_2 o) (frameInProof_69 o) (subringLieFinsuppLapply o S) (canonicalHeightsMvPolynomial_5 o) (lowCanonicalHeights o) (canonicalHeightsSubgroupZMod_13 o) (canonicalHeightsSubgroupZMod_11 o S)
theorem subgroupZModCanonicalHeights_3 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.DetRankCondition S :=
  PureShimura.SpecialClosureComplexity.lieClosureMkHu_2 (S := S) (powerSeriesCoefficientNorm o) (lieHcMin_3 o) (subgroupZMod_19 o) (lieTheorSubring o) (subgroupZMod_59 o)
theorem canonicalHeightsSubring_2 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.ContainsSpecialLinearCardCondition_2 S :=
  subgroupZModCanonicalHeights_3 o S (frameSubgroupZMod o S)
theorem canonicalHeightsSubring_4 (o : AllData) : PureShimura.SpecialClosureComplexity.FinrankAddSubgroupCondition :=
  PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition.canonicalHeights_10 (subringInProof_46 o) (subringLie o) (mvPolynomialInProof_68 o) (subringSubgroupZMod o)
theorem framePowBound_2 (o : AllData) : PureShimura.SpecialClosureComplexity.MemPtsSubMembershipCondition_2 :=
  PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition.generalTypeAdjoin_2 (canonicalHeightsSubring_4 o) (subringSubringLie_2 o) (subringSubringLie_4 o) (subringSubgroupZMod o) (submoduleMatrixCanonicalHeights o) (lieLieTheor o) (canonicalHeightsMvPolynomial_4 o)
theorem elimForAllData (o : AllData) : PureShimura.SpecialClosureComplexity.SubringPullCondition :=
  Nonempty.elim (subgroupSubalgebraSubring o) fun S => PureShimura.SpecialClosureComplexity.ForAllDataInProof.sMemEval (S := S) (allDataHcomapRange o) (subringInProof_46 o) (lieCanonicalHeights_2 o) (derivationCondition_4 o) (subgroupZModCanonicalHeights o) (frameInProof_69 o) (subringSubringLie_7 o) (framePowBound_2 o) (subringCanonicalHeights_4 o) (valuationBound_135 o) (frameSubmodule_4 o S)
theorem cardConditionSubring (_o : AllData) : PureShimura.E.LieSubgroupCondition :=
  PureShimura.E.FundamentalDomainIntegerLatticeTheory.isSymmEqFromRows
theorem cardCondition_51 (o : AllData) : PureShimura.IsAlgebraicSubringCondition_2.CardCondition_4 :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.signIdentityMatrix (subringInProof_46 o) (subringSubringLie o) (subringLie o) (ackBoundCardFactorial o) (matrixCondition_73 o) (uniformPoints_216 o)
theorem subringLieFrameSubmodule_2 (_o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.AuxiliaryModularForms.SubgroupCondition_6 S :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.auxCls_2 (S := S)
theorem subringLieFrameSubmodule (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.AuxiliaryModularForms.AlgEtaleCoordinatesCondition S :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.logPosSubmodule (S := S) (subringLie o) (mvPolynomialSubringLie o) (frameSubmodule_3 o S)
theorem submoduleSubmoduleValuationBound (_o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.IsAlgebraicSubringCondition_2.SubmoduleSubmoduleSubmoduleDep S :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.clsConstantZero (S := S)
theorem submoduleSubmodule_10 (o : AllData) : PureShimura.IsAlgebraicSubringCondition_2.submoduleSubmodule_2 :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.valuationBound_13 (allDataHcomapRange o)
theorem submoduleDep_15 (o : AllData) : PureShimura.IsAlgebraicSubringCondition_2.submoduleDep_5 :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.addBoundMinpolyIdentity (lieInProof_11 o) (lieInProof_10 o) (subringInProof_46 o) (subringLie o) (lieSubringLie o) (lieSubring o) (subgroupZMod_24 o) (subgroupZMod_33 o)
theorem allData_5 (o : AllData) : PureShimura.IsAlgebraicSubringCondition_2.MvPolynomialSubmoduleCondition_3 :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.continuousGtOfReal (subringInProof_46 o) (subringLie o)
theorem engelBoundSubmoduleSubmodule (o : AllData) : PureShimura.IsAlgebraicSubringCondition_2.ValuationSubringIsHomogeneous_2 :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.detNeDiagonal (subringInProof_46 o) (subringLie o) (subringInProof_52 o) (lieLieTheor o)
theorem idealInclusionSubmoduleSubmodule (_o : AllData) : PureShimura.IsAlgebraicSubringCondition_2.SubringNumberFieldCondition :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.idealInclusion
theorem engelBoundSubmoduleSubmodule_2 (o : AllData) : PureShimura.IsAlgebraicSubringCondition_2.PtsCardCarrierCondition :=
  PureShimura.IsAlgebraicSubringCondition_2.Q.matrixEqExp (subgroupZModSubmodule_2 o) (subgroupZModYPairCondition o)
theorem submoduleSubmoduleSubmoduleDep (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.IsAlgebraicSubringCondition_2.SubringSubalgebraCondition_6 S :=
  submoduleSubmoduleValuationBound o S (submoduleSubmodule_10 o) (submoduleDep_15 o) (allData_5 o) (engelBoundSubmoduleSubmodule o) (idealInclusionSubmoduleSubmodule o) (engelBoundSubmoduleSubmodule_2 o) (frameSubmoduleSubring o S)
theorem forAllDataEngelBound (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.SubmoduleCoprimeCondition S :=
  (PureShimura.AuxiliaryModularForms.ForAllDataInProof.engelBound (S := S) (allDataHcomapRange o) (subringInProof_46 o) (subringLie o) (mvPolynomialInProof_231 o) (lieLieTheor o) (lieLieTheor_2 o) (cardConditionSubring o) (cardCondition_51 o) (subringLieFrameSubmodule_2 o S) (subringLieFrameSubmodule o S) (engelBoundSubmoduleSubmodule_3 o) (submoduleSubmoduleSubmoduleDep o S)).1
theorem isoCoreHcoordEach (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.ExtSubalgebraCondition_2 S :=
  PureShimura.SpecialClosureComplexity.R.isoCore (S := S) (hcoordEach_3 o) (canonicalHeights_7 o) (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (canonicalHeightsSubgroupZMod o) (subgroupZModModel o) (subgroupZMod_23 o) (subgroupZModSubmodule o) (subgroupZMod_25 o) (subgroupZMod_32 o)
theorem findLieCanonicalHeights (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.SpecialClosureComplexity.ExtSubalgebraCondition S :=
  PureShimura.SpecialClosureComplexity.R.polynomialIdentityEqIdeal (S := S) (lieTheorSubring o) (findLie o) (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (lieHcMin o) (findFindLie o) (subgroupZModHscalar o) (subgroupZModModel o) (subgroupZMod_21 o) (subgroupZMod_31 o) (subgroupZModTypCondition o) (subgroupZModSubmodule_2 o) (subgroupZMod_14 o) (subgroupZModMatrixCondition o) (subgroupZMod_40 o) (subgroupZMod_35 o) (subgroupZMod_23 o) (lieMatrixCondition_2 o)
theorem fullCondition_27 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.GaloisRepresentations.ExtArtinLSeriesCondition S :=
  PureShimura.GaloisRepresentations.B.polynomialIdentityLog (S := S) (fun _ => (fullCondition_18 o)) (fullCondition_17 o) (fullCondition_13 o) (fullCondition_20 o) (fullCondition_9 o) (fullCondition_19 o) (fullCondition_14 o)
theorem fullConditionFullCondition_9 (_o : AllData) : PureShimura.SpecialClosureComplexity.NormedFieldCharZeroCondition :=
  PureShimura.SpecialClosureComplexity.expAevalIdentity.addBoundContinuous
theorem fullCondition_58 (o : AllData) : PureShimura.GaloisRepresentations.ValuationConditionLieCondition :=
  PureShimura.GaloisRepresentations.CardConditionSubmonoidEndCondition (lieCanonicalHeights_2 o)
theorem fullCondition_62 (o : AllData) : PureShimura.GaloisRepresentations.ValuationPrimesAevalIdentity_2 :=
  PureShimura.GaloisRepresentations.B1Impl.sepMatrix (lieCanonicalHeights_2 o) (fullCondition_14 o)
theorem fullCondition_53 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.GaloisRepresentations.SubmoduleSubalgebraCondition_5 S :=
  PureShimura.GaloisRepresentations.B.topFactorialBound (S := S) (fun _ => (fullCondition_18 o)) (fullCondition_17 o) (fullCondition_13 o) (fullCondition_20 o) (fullCondition_9 o) (fullCondition_19 o) (fullCondition_14 o) (fullCondition_23 o) (extInProof_109 o S)
theorem fullCondition_29 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.GaloisRepresentations.ExtArtinLSeriesCondition_2 S :=
  PureShimura.GaloisRepresentations.B.factorialBoundFactorial_2 (S := S) (lieCanonicalHeights_2 o) (fullConditionFullCondition_9 o) (fullCondition_9 o) (fullCondition_19 o) (fullCondition_14 o) (fullCondition_23 o) (fullCondition_11 o) (fullCondition_58 o) (fullCondition_62 o) (fun _ => (fullCondition_53 o S))
theorem fullCondition_64 (o : AllData) : PureShimura.GaloisRepresentations.SubfieldSubringCondition :=
  PureShimura.GaloisRepresentations.addBound_432 (lieLieTheor o) (lieCanonicalHeights_2 o) (subgroupZModMatrixCondition o)
theorem fullCondition_44 (o : AllData) : PureShimura.GaloisRepresentations.ValuationPrimesAevalIdentity :=
  PureShimura.GaloisRepresentations.B1Impl.replaceMatrix (lieCanonicalHeights_2 o)
theorem fullCondition_38 (_o : AllData) : PureShimura.GaloisRepresentations.PrimeCanonicalHeightsCondition :=
  PureShimura.GaloisRepresentations.fullCondition_5
theorem fullConditionFullCondition_8 (_o : AllData) : PureShimura.AdicIndexBounds.MatrixSubalgebraCondition :=
  PureShimura.AdicIndexBounds.expAevalIdentity.polynomialIdentityLog
theorem fullCondition_42 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.GaloisRepresentations.CasesZeroCondition S :=
  PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition.factorialBoundCut (S := S) (fullCondition_64 o) (fullCondition_44 o) (fullCondition_38 o) (fullCondition_19 o) (fullCondition_17 o) (fullCondition_58 o) (fullConditionFullCondition_8 o)
theorem fullCondition_39 (o : AllData) : PureShimura.GaloisRepresentations.subalgebraExpSym :=
  PureShimura.GaloisRepresentations.MulVecSingleOneCastInjectiveTheory.aevalIdentity_46 (lieTheorSubring o) (findLie o)
theorem fullConditionLogBound (_o : AllData) : PureShimura.GaloisRepresentations.logBound_19 :=
  PureShimura.GaloisRepresentations.logBound_230
theorem fullCondition_50 (_o : AllData) : PureShimura.GaloisRepresentations.DetDiagonalFMembershipCondition_2 :=
  PureShimura.GaloisRepresentations.A.finrankStrongInductionOn
theorem fullCondition_63 (o : AllData) : PureShimura.GaloisRepresentations.DetDiagonalFMembershipCondition :=
  PureShimura.GaloisRepresentations.MonoCondition.submoduleCastPos (fullConditionFullCondition_8 o) (fullCondition_50 o)
theorem fullCondition_32 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.GaloisRepresentations.IsProbabilityMeasureCondition S :=
  PureShimura.GaloisRepresentations.MonoCondition.fixedFieldMemIcc (S := S) (fullCondition_39 o) (fullConditionLogBound o) (fullCondition_63 o) (fullCondition_23 o) (fullCondition_64 o) (fullCondition_58 o)
theorem fullCondition_34 (_o : AllData) : PureShimura.GaloisRepresentations.ArithmeticBoundConditionCondition :=
  PureShimura.GaloisRepresentations.finInProof_11
theorem fullCondition_55 (_o : AllData) : PureShimura.GaloisRepresentations.PrimeNumberFieldCondition :=
  PureShimura.GaloisRepresentations.B.oneIdentity_20
theorem fullCondition_49 (o : AllData) : PureShimura.GaloisRepresentations.RangeFilterFiniteDimensional :=
  PureShimura.GaloisRepresentations.subgroupInProof.haveIIntermediateField (fullCondition_34 o) (fullCondition_18 o) (fullCondition_17 o) (fullCondition_55 o)
theorem fullCondition_56 (_o : AllData) : PureShimura.GaloisRepresentations.SubmoduleCardCondition_2 :=
  PureShimura.GaloisRepresentations.A.degreeEqPow
theorem fullCondition_61 (_o : AllData) : PureShimura.GaloisRepresentations.LieSubCondition_2 :=
  PureShimura.GaloisRepresentations.A.measureMa
theorem fullCondition_57 (o : AllData) : PureShimura.GaloisRepresentations.RangeFilterMatrixCondition :=
  PureShimura.GaloisRepresentations.subgroupInProof_6.impHa (fullCondition_34 o)
theorem fullCondition_31 (o : AllData) : PureShimura.GaloisRepresentations.MvPolynomialSubgroupCondition :=
  PureShimura.GaloisRepresentations.B1Impl.oneLtLog (lieCanonicalHeights_2 o)
theorem fullCondition_37 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.GaloisRepresentations.ArtinLSeriesCondition_6 S :=
  PureShimura.GaloisRepresentations.subgroupInProof_6.uniformBoundsArtinLSeries (S := S) (fun _ => (fullCondition_49 o)) (fullCondition_56 o) (fullCondition_61 o) (fullCondition_9 o) (fullCondition_57 o) (fullCondition_34 o) (fullCondition_23 o) (fullCondition_64 o) (fullCondition_58 o) (fullCondition_39 o) (fullCondition_31 o)
theorem fullCondition_43 (_o : AllData) : PureShimura.GaloisRepresentations.DifferentiableDimCondition :=
  PureShimura.GaloisRepresentations.leAntisymmFinrankBound
theorem fullCondition_52 (_o : AllData) : PureShimura.GaloisRepresentations.DiagonalFMembershipSubalgebra :=
  PureShimura.GaloisRepresentations.A.submodulePderivGt
theorem fullCondition_40 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.GaloisRepresentations.ArtinLSeriesCondition_8 S :=
  PureShimura.GaloisRepresentations.subgroupInProof_6.valuationBound_5 (S := S) (fun _ => (fullCondition_18 o)) (fullCondition_17 o) (fullCondition_55 o) (fullCondition_9 o) (fullCondition_57 o) (fullCondition_34 o) (fullCondition_23 o) (fullCondition_64 o) (fullCondition_58 o) (fullCondition_39 o) (fullCondition_43 o) (fullCondition_31 o) (fullCondition_52 o) (valuationBound_148 o)
theorem fullCondition_35 (_o : AllData) : PureShimura.GaloisRepresentations.ValuationSubringIsHomogeneous :=
  PureShimura.GaloisRepresentations.B1Impl.impCoprimeFactorialOfLt
theorem fullCondition_45 (o : AllData) : PureShimura.GaloisRepresentations.FiniteDimensionalFinrankCondition_2 :=
  PureShimura.GaloisRepresentations.isFractionRingIsAlgebraicIff (fullConditionFullCondition_8 o)
theorem fullCondition_36 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.GaloisRepresentations.ArtinLSeriesCondition_10 S :=
  PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition.matrixAckMembership (S := S) (canonicalHeights_7 o) (lieCanonicalHeights_2 o) (fullCondition_35 o) (fullCondition_45 o) (fullCondition_23 o) (fullCondition_19 o) (fullCondition_34 o) (fullCondition_39 o) (fullCondition_31 o) (fullCondition_58 o) (fullCondition_64 o) (fullConditionFullCondition_8 o)
theorem fullCondition_48 (o : AllData) : PureShimura.GaloisRepresentations.MatrixContainsSpecialLinearCondition :=
  PureShimura.GaloisRepresentations.B1Impl.continuousLinearMapProj (lieCanonicalHeights_2 o)
theorem fullCondition_51 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.GaloisRepresentations.CoefficientNormFamCondition_2 S :=
  PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition.residueIffSub (S := S) (squarefreeConditionAlgebIdentity_2 o S) (fullCondition_17 o) (fullCondition_12 o) (fullConditionFullCondition_8 o) (fullCondition_48 o) (fullCondition_58 o) (fullCondition_19 o) (lieLieTheor o)
theorem fullConditionFullCondition_7 (_o : AllData) : PureShimura.E.ModelSequenceOfBlowupsCondition_2 :=
  PureShimura.E.algebraMapIdentity_4
theorem fullCondition_59 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.GaloisRepresentations.ExtSubalgebraCondition_3 S :=
  PureShimura.GaloisRepresentations.MvPowerSeriesMonomialCondition.absoluteValueEqNorm (S := S) (squarefreeConditionAlgebIdentity_2 o S) (fullCondition_17 o) (fullCondition_12 o) (fullConditionFullCondition_8 o) (fullConditionFullCondition_7 o)
theorem subalgebraInProof_206 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.E.subalgebraInProof_25 S :=
  PureShimura.SpecialClosureComplexity.subalgebraInProof_122 (S := S) (extInProof_109 o S) (subgroupZModCanonicalHeights o) (frameSubgroupZMod o S) (canonicalHeightsSubring_2 o S) (matrixMvPolynomial_23 o S) (elimForAllData o) (forAllDataEngelBound o S) (isoCoreHcoordEach o S) (findLieCanonicalHeights o S) (fullCondition_27 o S) (fullCondition_29 o S) (fullCondition_42 o S) (fullCondition_32 o S) (fullCondition_37 o S) (fullCondition_40 o S) (fullCondition_36 o S) (fullCondition_51 o S) (fullCondition_59 o S)
theorem topSubmoduleCondition_4 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.Top.SubmoduleCondition_17 S :=
  PureShimura.BinaryPolynomialImpl.ForAllDataInProof.all (S := S) (powerSeriesCoefficientNorm o) (coefficientNormInProof_6 o) (schemeSettingCoefficientNorm o) (hselfUnfoldAllData o) (hselfUnfold_2 o) (hselfUnfold_3 o) (mvPolynomialAllData o) (mvPolynomialInProof_62 o) (mvPolynomialHcMin_3 o) (coefficientNormHselfUnfold_7 o) (schemeSettingHcHbase o) (mvPolynomialHcMin_2 o) (mvPolynomialHcMin o) (mvPolynomialInProof_171 o) (hcMinCoefficientNorm o) (schemeSettingSubmoduleMatrix_2 o) (coefficientNormInProof_7 o) (coefficientNormSchemeSetting o) (subIffBoundBound o) (subIff_32 o) (subgroupZMod_74 o) (hcoordEach_3 o) (lieInProof_70 o) (lieMatrixCondition o) (canonicalHeights_7 o) (lieLieTheor o) (lieCanonicalHeights_2 o) (lieHcMin_3 o) (canonicalHeightsSubgroupZMod o) (subalgebraInProof_165 o) (subgroupZMod_73 o) (subgroupZModSubgroup o) (yUCondition o) (subgroupZModSubmodule o) (subgroupZMod_25 o) (subgroupZModDerivationCondition o) (subgroupZModHscalar o) (subgroupZModModel o) (subgroupZMod_21 o) (subgroupZMod_31 o) (subgroupZModTypCondition o) (subgroupZModSubmodule_2 o) (subgroupZMod_23 o) (subgroupZMod_14 o) (subgroupZModYPairCondition o) (subgroupZModSubmodule_4 o) (subgroupZMod_78 o) (topInProof_33 o) (subalgebraInProof_89 o) (subalgebraInProof_62 o) (subalgebraInProof_55 o) (subalgebraInProof_94 o) (subalgebraInProof_107 o) (subalgebraInProof_124 o S) (fullCondition_13 o) (fullCondition_20 o) (fullCondition_9 o) (fun _ => (fullCondition_18 o)) (fullCondition_17 o) (fullCondition_23 o) (fullCondition_19 o) (fullCondition_14 o) (fullCondition_11 o) (fullCondition_12 o) (extInProof_109 o S) (matrixMvPolynomial_23 o S) (subalgebraInProof_206 o S)
theorem topSubgroupTop (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.ContainsSpecialLinearCondition S :=
  topSubgroup o (topInProof_33 o) (topInProof_40 o) (topInProof_44 o) S (topSubmoduleCondition_4 o S)
theorem subgroupSubalgebraSubring_2 (_o : AllData) : PureShimura.H.SubIffHscalarCondition :=
  PureShimura.MonodromyBounds.PbImpl.ht
theorem lieTheorHscalar (o : AllData) : PureShimura.G.MinpolyIdentityFderivGtCondition :=
  PureShimura.naturalInProof_48.analyticAtEqFderivGt (lieLieTheor o) (lieTheor o) (lieLieTheor_3 o) (lieTheorSubring_2 o)
theorem lieTheorHscalar_2 (o : AllData) : PureShimura.G.MetricBallCondition_2 :=
  PureShimura.naturalInProof_48.metricBall (coefficientNormHselfUnfold o) (lieTheor o) (lieLieTheor_3 o)
theorem submoduleField_4 (o : AllData) : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField :=
  OptimalSubvarieties.ThetaGaloisOrbits.canonicalHeights_2 (hscalarAllHscalar o)
theorem intermediateFieldInProof_55 (_o : AllData) : OptimalSubvarieties.ThetaGaloisOrbits.K.intermediateFieldInProof_16 :=
  OptimalSubvarieties.ThetaGaloisOrbits.K.intermediateFieldInProof_40
theorem submoduleFieldIntermediateField (o : AllData) : OptimalSubvarieties.ThetaGaloisOrbits.SubfieldDerivationCondition :=
  OptimalSubvarieties.ThetaGaloisOrbits.K.charZeroCharZeroOfInjectiveRingHom (submoduleField_4 o) (intermediateFieldInProof_55 o)
theorem submoduleMatrixSupportCard (o : AllData) : OptimalSubvarieties.SubringCharZeroCondition_2 :=
  OptimalSubvarieties.MatrixTopCondition.idealMvPolynomial_24 (binaryPolynomialSubmoduleMatrix o) (submoduleMatrix_44 o)
theorem forAllDataSubring_3 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.H.NumberFieldSubalgebraCondition S :=
  PureShimura.Z.ForAllDataInProof.logHeightLeFinrank_2 (S := S) (subringInProof_46 o) (subringLie o) (subringInProof_87 o) (subringLieTheor o) (lieSubringLie o) (lieSubring o) (subringInProof_52 o) (lieTheorHscalar o) (lieTheorHscalar_2 o) (submoduleMatrixSubringLie o) (subgroupZModYPairCondition o) (subgroupZModSubmodule_2 o) (submoduleFieldIntermediateField o) (submoduleField_4 o) (submoduleMatrixSupportCard o) (subringLie_2 o) (submoduleMatrixCoefficientNorm o) (powerSeriesCoefficientNorm o) (coefficientNormHselfUnfold o) (denSymAllData o) (powerSeriesCoefficientNorm_2 o) (forAllData_3 o) (valuationBound_50 o) (hcoordEach_3 o) (hscalarInProof_3 o)
theorem hcomapRangeForAllData (_o : AllData) : PureShimura.H.IsConnectedCondition_2 :=
  PureShimura.H.U.addBoundCls_2
theorem hcomapRangeForAllData_2 (_o : AllData) : PureShimura.H.CanonicalHeightsPowerSeriesCondition :=
  PureShimura.H.U.hcomapRange
theorem uniformPoints_39 (_o : AllData) : PureShimura.H.CharZeroIsAlgClosedCondition_17 :=
  PureShimura.H.IsPrimeMvPolynomialCondition.isAlgebraicFieldSubring
theorem uniformPointsSubgroupSubalgebra (_o : AllData) : PureShimura.H.SubringSpanBoundCondition :=
  PureShimura.H.DivMulCommImpLeftTheory.uniformPoints_3
theorem subgroupSubalgebra_5 (o : AllData) : PureShimura.H.SubgroupModelCondition :=
  PureShimura.H.U.hsdImpl (uniformPointsSubgroupSubalgebra o) (allDataHcomapRange o)
theorem subgroupSubalgebraEquivPerm (_o : AllData) : PureShimura.H.CanonicalHeightsCondition :=
  PureShimura.H.E.intCard
theorem subgroupSubalgebra_27 (_o : AllData) : PureShimura.MonodromyBounds.CanonicalHeightsSubmoduleCondition_2 :=
  PureShimura.MonodromyBounds.PbImpl.matrixEqMul_6
theorem equivPerm_12 (_o : AllData) : PureShimura.MonodromyFramework.MatrixIntermediateFieldCondition_3 :=
  PureShimura.MonodromyFramework.mulGtDenSym_2
theorem subgroupSubalgebraSubmodule_3 (_o : AllData) : PureShimura.H.supportMonomialSubalgebraCondition :=
  PureShimura.MonodromyBounds.PbImpl.polynomialIdentityExistsNatGe
theorem subgroupSubalgebra_10 (_o : AllData) : PureShimura.MonodromyBounds.MvPolynomialSubgroupCondition_31 :=
  PureShimura.MonodromyBounds.PbImpl.impAckBound
theorem subgroupSubalgebraSubmodule_2 (_o : AllData) : PureShimura.MonodromyBounds.submoduleInProof_70 :=
  PureShimura.MonodromyBounds.PbImpl.colIdentity
theorem subgroupSubalgebra_13 (_o : AllData) : PureShimura.MonodromyBounds.AevalIdentityArithmeticAction :=
  PureShimura.MonodromyBounds.PbImpl.valuationEqOne_5
theorem subgroupSubalgebra_25 (_o : AllData) : PureShimura.MonodromyBounds.MvPolynomialSubgroupCondition_24 :=
  PureShimura.MonodromyBounds.PbImpl.prodEqOne
theorem subgroupSubalgebra_15 (_o : AllData) : PureShimura.MonodromyBounds.MatrixIsNilpotentCondition :=
  PureShimura.MonodromyBounds.PbImpl.subIdentityEval
theorem subgroupSubalgebra_17 (o : AllData) : PureShimura.MonodromyBounds.AnalyticOnNhdMapsToCondition_3 :=
  subgroupSubalgebra_25 o (canonicalHeights_7 o) (subringLie o) (subgroupSubalgebraSubmodule_3 o) (subgroupSubalgebra_13 o) (subgroupSubalgebra_15 o)
theorem subgroupSubalgebra_29 (o : AllData) : PureShimura.MonodromyBounds.SymCondition_3 :=
  PureShimura.MonodromyBounds.FderivRestrictScalarsSubAddTheory.evalEqZero_3 (idealConditionIdealCondition o) (submoduleMatrixIdealCondition_5 o) (subgroupSubringSubring o)
theorem canonicalHeightsSubringLie_2 (o : AllData) : PureShimura.H.MvPolynomialIsConnectedCondition_3 :=
  PureShimura.H.IsPrimeMvPolynomialCondition.hconnSubgroupSubalgebra (canonicalHeights_7 o) (lieCanonicalHeights_2 o) (subringLie o) (subgroupSubring_2 o) (subgroupSubringSubring o)
theorem subgroupSubalgebra_6 (o : AllData) : PureShimura.MonodromyBounds.MvPolynomialSubgroupCondition_3 :=
  subgroupSubalgebra_29 o (canonicalHeights_7 o) (lieLieTheor o) (lieCanonicalHeights_2 o) (lieHcMin o) (canonicalHeightsSubgroupZMod o) (subringLie o) (subringInProof_139 o) (hImageDisjoint_2 o) (canonicalHeightsSubringLie_2 o)
theorem subgroupSubalgebra_12 (_o : AllData) : PureShimura.MonodromyBounds.IsHomogeneousAevalCondition :=
  PureShimura.MonodromyBounds.PbImpl.mvPolynomialIdentity_8
theorem subgroupSubalgebra_16 (_o : AllData) : PureShimura.MonodromyBounds.SubmonoidCondition :=
  PureShimura.MonodromyBounds.PbImpl.aevalEqSpan
theorem subgroupSubalgebra_7 (o : AllData) : PureShimura.MonodromyBounds.MatrixContainsSpecialLinearCondition :=
  PureShimura.MonodromyBounds.Ab.continuousLinearMapProj (canonicalHeights_7 o)
theorem subgroupSubalgebra_26 (_o : AllData) : PureShimura.MonodromyBounds.CanonicalHeightsCoreCondition :=
  PureShimura.MonodromyBounds.Ab.genMulMembership
theorem subgroupSubalgebra_23 (_o : AllData) : PureShimura.MonodromyBounds.LieLinearIndependentCondition :=
  PureShimura.MonodromyBounds.Ab.idealIdentityCard
theorem subgroupSubalgebra_20 (o : AllData) : PureShimura.MonodromyBounds.SubmoduleCoreCondition_2 :=
  subgroupSubalgebra_26 o (canonicalHeights_7 o) (subgroupSubalgebra_13 o) (subgroupSubalgebra_15 o) (subgroupSubalgebra_16 o) (subgroupSubalgebra_23 o)
theorem subgroupSubalgebra_19 (_o : AllData) : PureShimura.MonodromyBounds.CoefficientNormCondition :=
  PureShimura.MonodromyBounds.Ab.haveIAlgebraMap
theorem subgroupSubalgebraCanonicalHeights (_o : AllData) : PureShimura.H.ContainsSpecialLinearCardCondition :=
  PureShimura.H.OfRealHomEqCoeDiagonalMulVecSingleTheory.colLeSpan
theorem subgroupSubalgebra_24 (o : AllData) : PureShimura.MonodromyBounds.SubfieldAddSubmonoidCondition :=
  subgroupSubalgebra_19 o (canonicalHeights_7 o) (lieLieTheor o) (lieLieTheor_2 o) (lieCanonicalHeights_2 o) (lieHcMin_2 o) (subgroupSubalgebra_7 o) (subgroupSubalgebraCanonicalHeights o)
theorem subgroupSubalgebra_21 (_o : AllData) : PureShimura.MonodromyBounds.MatrixAnalyticOnNhdCondition_2 :=
  PureShimura.MonodromyBounds.PbImpl.subMemSubmodule
theorem subgroupSubalgebra_8 (o : AllData) : PureShimura.MonodromyBounds.EqvSymCondition :=
  subgroupSubalgebra_21 o (subgroupSubalgebraSubmodule_3 o) (subgroupSubalgebra_13 o)
theorem subgroupSubalgebra_18 (_o : AllData) : PureShimura.MonodromyBounds.ArithmeticActionCondition_4 :=
  PureShimura.MonodromyBounds.Ab.genIdentity
theorem subgroupSubalgebra_22 (o : AllData) : PureShimura.MonodromyBounds.DifferentiableCondition :=
  PureShimura.MonodromyBounds.Ab.baseSuppIdentity (subringLie o) (lieTheor o) (lieLieTheor_3 o)
theorem subgroupSubalgebra_30 (_o : AllData) : PureShimura.MonodromyBounds.CoefficientNormExpCondition :=
  PureShimura.MonodromyBounds.Ab.gramCard
theorem subgroupSubalgebra_28 (o : AllData) : PureShimura.MonodromyBounds.FamSubmonoidCondition :=
  subgroupSubalgebra_30 o (canonicalHeights_7 o) (subgroupSubalgebraCanonicalHeights_2 o) (subgroupSubalgebra_16 o)
theorem subgroupSubalgebra_14 (o : AllData) : PureShimura.MonodromyBounds.ExpLieCondition :=
  subgroupSubalgebra_18 o (lieLieTheor o) (subgroupSubalgebraSubringLie o) (subgroupSubalgebra_13 o) (subgroupSubalgebra_8 o) (subgroupSubalgebra_7 o) (subgroupSubalgebra_22 o) (subgroupSubalgebra_28 o)
theorem subgroupSubalgebraCanonicalHeights_3 (o : AllData) : PureShimura.H.IdealMvPolynomialCondition_8 :=
  subgroupSubalgebra_27 o (canonicalHeights_7 o) (lieLieTheor o) (lieHcMin o) (equivPerm_12 o) (equivPermSubgroupSubalgebra_2 o) (subgroupSubalgebraSubmodule o) (subgroupSubalgebraSubmodule_3 o) (subgroupSubalgebra_10 o) (subgroupSubalgebraSubmodule_2 o) (subgroupSubalgebra_13 o) (subgroupSubalgebra_17 o) (subgroupSubalgebra_6 o) (subgroupSubalgebra_12 o) (subgroupSubalgebra_16 o) (subgroupSubalgebra_7 o) (subgroupSubalgebra_20 o) (subgroupSubalgebra_24 o) (subgroupSubalgebra_8 o) (subgroupSubalgebra_14 o)
theorem submoduleSubIff_2 (_o : AllData) : PureShimura.MonodromyFramework.SubmoduleCharZeroCondition_2 :=
  PureShimura.MonodromyFramework.denSymInlInr_4
theorem submoduleSubIff (_o : AllData) : PureShimura.MonodromyFramework.MatrixIntermediateFieldCondition :=
  PureShimura.MonodromyFramework.denSymInlInr_2
theorem subIffSubgroup_2 (o : AllData) : PureShimura.H.SubringMvPolynomialCondition_3 :=
  PureShimura.H.U.existsMvPolynomialAeval_2 (powerSeriesCoefficientNorm_2 o)
theorem subringLieUniformBounds (o : AllData) : PureShimura.H.SubringCharZeroCondition :=
  PureShimura.H.E.evalEqFderiv (subringLie o) (uniformBounds_32 o) (allDataDenSym o) (submoduleSubIff_2 o) (submoduleSubIff o) (subgroupRel o) (submoduleCoefficientNorm_2 o) (subIffSubgroup_2 o) (relSubgroupRel o) (hcoordEachSubIff o) (hcoordEachIdealMembership o)
theorem matrixIdentitySubgroupRel (o : AllData) : PureShimura.H.ExpSpanBoundCondition :=
  PureShimura.H.DivMulCommImpLeftTheory.matrixIdentity_5 (forAllDataSubring o)
theorem subgroupRelMvPolynomial (o : AllData) : PureShimura.H.SubringCharZeroCondition_4 :=
  PureShimura.H.E.isIntegralDistinct (subgroupRel o) (forAllDataHcoordEach_2 o) (subIffDecayLog o) (matrixIdentitySubgroupRel o)
theorem mvPolynomialInProof_253 (o : AllData) : PureShimura.H.SubringCharZeroCondition_3 :=
  PureShimura.H.E.mvPolynomialEqAeval_2 (allDataKeyHconn_3 o) (mvPolynomialInProof_48 o) (submoduleCoefficientNorm_2 o) (submoduleMatrixIdealCondition o) (submoduleMatrixCoefficientNorm o)
theorem subringSpanBound_2 (_o : AllData) : PureShimura.H.CardAlgebraicIndependentCondition :=
  PureShimura.H.FactorizationProdApplyDivXEqZeroTheory.mvPolynomialMemP
theorem subringSpanBound_3 (o : AllData) : PureShimura.H.ValuationCondition_20 :=
  PureShimura.H.SubringClassBasTheory.vEqAlgebraicIndependent (subringSpanBound_2 o)
theorem subringSpanBound (o : AllData) : PureShimura.H.MvPolynomialAevalCondition_10 :=
  PureShimura.H.PowFstPowSndTheory.subtypeEqAeval (powerSeriesCoefficientNorm o) (subringInProof_52 o)
theorem spanBound_22 (_o : AllData) : PureShimura.H.ValuationSubringVolumeCondition :=
  PureShimura.H.NormHomNormHomApplyTheory.spanBound
theorem spanBound_17 (o : AllData) : PureShimura.H.RangeGenCondition :=
  subringSpanBound_3 o (subIffSubgroup_2 o) (subringSpanBound o) (spanBound_22 o)
theorem spanBoundMvPolynomial (o : AllData) : PureShimura.H.SubringCharZeroCondition_6 :=
  PureShimura.H.U.minpolySeparable_3 (uniformPointsSubgroupSubalgebra o) (allDataHcomapRange o) (spanBound_17 o)
theorem mvPolynomialHcoordEach (o : AllData) : PureShimura.H.SubringCharZeroCondition_2 :=
  PureShimura.H.E.mvPolynomialIffHyperfilter (mvPolynomialInProof_48 o) (matrixIdentitySubgroupRel o) (coefficientNormAllData o)
theorem mvPolynomialHcoordEach_2 (o : AllData) : PureShimura.H.SubringCharZeroCondition_7 :=
  PureShimura.H.E.colIdentityReplace (mvPolynomialInProof_48 o) (coefficientNormAllData o)
theorem canonicalHeights_45 (o : AllData) : PureShimura.H.CanonicalHeightsImpl :=
  subgroupSubalgebraEquivPerm o (subgroupSubalgebraCanonicalHeights_3 o) (subringLieUniformBounds o) (subgroupRelMvPolynomial o) (subgroupSubalgebra_5 o) (mvPolynomialInProof_253 o) (spanBoundMvPolynomial o) (mvPolynomialHcoordEach o) (mvPolynomialHcoordEach_2 o) (hcoordEach_5 o) (coefficientNormAllData o) (coefficientNormInProof_8 o) (ncardCardIdealCondition o) (idealConditionCoefficientNorm o) (equivPerm_12 o)
theorem uniformPointsSubgroupSubalgebra_2 (o : AllData) : PureShimura.H.SubringNumberFieldCondition :=
  hcomapRangeForAllData_2 o (forAllDataStar_3 o) (forAllDataStar_2 o) (forAllDataStar o) (relSubgroupRel o) (idealConditionAll o) (allSubgroupRel o) (allAdjoinMembership o) (uniformPoints_39 o) (subgroupSubalgebra_5 o) (canonicalHeights_45 o)
theorem uniformBoundsValuationIdentity (_o : AllData) : PureShimura.H.ValuationCondition_19 :=
  PureShimura.H.U.uniformBounds_9
theorem spanBound_21 (o : AllData) : PureShimura.H.arithmeticActionSubring true :=
  uniformBoundsValuationIdentity o (uniformPointsSubgroupSubalgebra o) (spanBound_17 o) (valuationIdentityAll o) (hscalarAllHscalar o)
theorem spanBound_19 (_o : AllData) : PureShimura.H.SubmoduleConditionTorsionPoints :=
  PureShimura.H.U.spanBound_4
theorem allData_4 (_o : AllData) : PureShimura.H.CharZeroIsAlgClosedCondition_32 :=
  PureShimura.H.IsPrimeMvPolynomialCondition.monomialEqPow
theorem allData_7 (_o : AllData) : PureShimura.H.SubalgebraFinrankCondition_4 :=
  PureShimura.H.TowEqFalseIffTheory.fderivLeNonnegative
theorem spanBoundUniformPoints (_o : AllData) : PureShimura.H.ForAllDataIsLocalRingCondition :=
  PureShimura.H.FactorizationProdApplyDivXEqZeroTheory.powDvdIdeal
theorem spanBoundUniformPoints_2 (_o : AllData) : PureShimura.H.ForAllDataValuationSubringCondition :=
  PureShimura.H.IsPrimeMvPolynomialCondition.isAlgebraicFieldCoeffMembership
theorem spanBoundUniformPoints_3 (_o : AllData) : PureShimura.N.ValueGroupValuationSubringCondition :=
  PureShimura.H.IsPrimeMvPolynomialCondition.algebraicIndependent
theorem spanBoundUniformPoints_4 (o : AllData) : PureShimura.H.FrameConditionCondition :=
  allData_7 o (uniformPointsSubgroupSubalgebra o) (subringSpanBound o) (spanBound_17 o) (uniformPoints_39 o) (spanBoundUniformPoints o) (spanBoundUniformPoints_2 o) (spanBoundUniformPoints_3 o)
theorem spanBoundAllHscalar (o : AllData) : PureShimura.H.arithmeticActionSubring false :=
  spanBound_19 o (subringSpanBound_2 o) (subIffSubgroup_2 o) (allData_4 o) (spanBoundUniformPoints_4 o) (allHscalar o) (hscalarAllHscalar o)
theorem aevalIffSubgroupZMod (_o : AllData) : PureShimura.H.CharZeroIsAlgClosedCondition_26 :=
  PureShimura.H.SubSubSubCancelLeftSInfLeTheory.aevalIff_3
theorem submoduleInProof_466 (_o : AllData) : PureShimura.HeckeWronskians.DetConditionSubIffCondition :=
  PureShimura.HeckeWronskians.BallEncardCondition.subringTotalDegree
theorem canonicalHeightsSubringLie (o : AllData) : PureShimura.H.SubmoduleSizeNumberFieldCondition :=
  PureShimura.H.DivisorsPrimePowOneMemDivisorsTheory.sMemEval (allDataHcomapRange o) (canonicalHeights_7 o) (subringSubgroupZMod o)
theorem lieTheorLie (o : AllData) : PureShimura.H.BaseConditionMvPolynomialCondition :=
  PureShimura.H.EqZeroOfAbsDerivLeMulAbsSelfOfEqTheory.arithmeticActionOneMulVec (lieTheor o) (lieLieTheor_2 o) (submoduleMatrixCanonicalHeights o) (canonicalHeightsMvPolynomial o) (subringLieSubmoduleCondition_2 o)
theorem lieLieTheor_4 (o : AllData) : PureShimura.H.SubringPullCondition :=
  canonicalHeightsSubringLie o (lieInProof_11 o) (lieInProof_10 o) (lieTheor o) (lieLieTheor_3 o) (lieTheorLie o)
theorem adjoinMembershipSubmodule (_o : AllData) : PureShimura.H.PolynomialMonicCondition_5 :=
  PureShimura.H.FactorizationProdApplyDivXEqZeroTheory.adjoinMembership_2
theorem submoduleInProof_513 (o : AllData) : PureShimura.HeckeWronskians.SubringComapIdentityCondition :=
  PureShimura.HeckeWronskians.PairwiseOfForallProdEqTheory.mulIdentityCard (torAdjoinMembership_2 o) (adjoinMembershipSubmodule o)
theorem submoduleInProof_345 (o : AllData) : PureShimura.HeckeWronskians.KernelIsMarkovKernelCondition :=
  PureShimura.HeckeWronskians.E.cardBound_12 (subgroupZMod_14 o) (canonicalHeightsSubgroupZMod o)
theorem submoduleInProof_310 (_o : AllData) : PureShimura.HeckeWronskians.SubsemiringDepSubmoduleCondition :=
  PureShimura.HeckeWronskians.E.factorialBoundCut
theorem submoduleSubmoduleCondition (_o : AllData) : PureShimura.HeckeWronskians.SubmoduleCondition_38 :=
  PureShimura.HeckeWronskians.E.lab
theorem submoduleMeasurableCondition (o : AllData) : PureShimura.HeckeWronskians.MeasurableCondition_2 :=
  PureShimura.HeckeWronskians.P.boundedDegreeRename_2 (lieInProof_11 o) (lieInProof_10 o) (subringInProof_46 o) (canonicalHeights_7 o) (lieSubring o) (subgroupZMod_20 o)
theorem submoduleInProof_295 (o : AllData) : PureShimura.HeckeWronskians.PolynomialNatDegreeCondition :=
  PureShimura.HeckeWronskians.Q.minpolySeparable_2 (subringInProof_46 o) (subgroupZMod_24 o) (subgroupZMod_14 o)
theorem submoduleInProof_451 (_o : AllData) : PureShimura.HeckeWronskians.CanonicalHeightsSubringCondition_3 :=
  PureShimura.HeckeWronskians.E.cardDistinct
theorem submoduleInProof_495 (_o : AllData) : PureShimura.HeckeWronskians.MatrixConditionIsDomainCondition :=
  PureShimura.HeckeWronskians.DvdOfMulRightDvdExistsConsOfLengthTheory.mvPolynomialPolynomial_7
theorem submoduleInProof_390 (_o : AllData) : PureShimura.HeckeWronskians.FiniteDimensionalMatrixCondition :=
  PureShimura.HeckeWronskians.PbImpl.evalEqDerivative_2
theorem submoduleInProof_291 (o : AllData) : PureShimura.HeckeWronskians.ElimCardSubalgebraCondition :=
  PureShimura.HeckeWronskians.Q.minpolyIdentityLie (subringInProof_46 o) (lieSubringLie o)
theorem submoduleInProof_352 (o : AllData) : PureShimura.HeckeWronskians.SubsemiringDepEndCondition :=
  PureShimura.HeckeWronskians.PairwiseOfForallProdEqTheory.torAdjoinMembership (torAdjoinMembership_2 o) (adjoinMembershipSubmodule o)
theorem submoduleInProof_433 (_o : AllData) : PureShimura.HeckeWronskians.MatrixDimCondition :=
  PureShimura.HeckeWronskians.PbImpl.mulEqDiagonal_2
theorem submoduleInProof_441 (_o : AllData) : PureShimura.HeckeWronskians.MatrixConditionMvPolynomialCondition :=
  PureShimura.HeckeWronskians.DvdOfMulRightDvdExistsConsOfLengthTheory.mvPolynomialCoeff_6
theorem submoduleInProof_435 (_o : AllData) : PureShimura.HeckeWronskians.ElimCardSubCondition :=
  PureShimura.HeckeWronskians.DvdOfMulRightDvdExistsConsOfLengthTheory.factorialInProof_111
theorem submoduleInProof_481 (o : AllData) : PureShimura.HeckeWronskians.SubalgebraIsDomainCondition :=
  PureShimura.HeckeWronskians.P.padicAlgCl_2 (powerSeriesCoefficientNorm o) (lieInProof_11 o) (lieInProof_10 o) (subringInProof_46 o) (canonicalHeights_7 o) (lieLieTheor o) (lieHcMin_3 o) (subgroupZMod_19 o) (lieSubring o) (subgroupZMod_24 o) (subgroupZMod_33 o) (subgroupZMod_20 o) (subgroupZModSubmodule_2 o) (subgroupZModYPairCondition o) (submoduleInProof_291 o) (submoduleInProof_352 o) (submoduleInProof_433 o) (submoduleInProof_441 o) (submoduleInProof_435 o)
theorem submoduleInProof_510 (o : AllData) : PureShimura.HeckeWronskians.PlaceGenusCondition :=
  submoduleInProof_451 o (lieTheor o) (canonicalHeights_7 o) (lieLieTheor o) (subringSubringSubmodule o) (subringInProof_52 o) (subringInProof_46 o) (submoduleInProof_495 o) (submoduleInProof_390 o) (submoduleInProof_345 o) (submoduleInProof_349 o) (submoduleMeasurableCondition o) (submoduleInProof_481 o)
theorem submoduleCanonicalHeights_2 (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.H.SubmoduleSubringCondition S :=
  submoduleInProof_466 o (canonicalHeights_7 o) (lieHcMin_3 o) (subringLie o) (subringInProof_46 o) (subgroupZModModel o) (subgroupZModSubmodule_2 o) (subgroupZModYPairCondition o) (lieLieTheor_4 o) (submoduleInProof_513 o) (submoduleInProof_345 o) (submoduleInProof_310 o) (submoduleSubmoduleCondition o) (submoduleInProof_347 o) (submoduleMeasurableCondition o) (submoduleInProof_295 o) (submoduleInProof_510 o) S
theorem subgroupSubalgebraSpanBound (o : AllData) (S : PureShimura.EvenAevalIdentityValuationData) : PureShimura.AffineHeightInlIdentityCondition S :=
  PureShimura.MonodromyBounds.idealMembershipAddBound (S := S) (subgroupSubalgebraSubring_2 o) (fun S => (forAllDataSubring_3 o S)) (hcomapRangeForAllData o) (lieLieTheor o) (forAllData_3 o) (uniformPointsSubgroupSubalgebra_2 o) (spanBound_21 o) (spanBoundAllHscalar o) (aevalIffSubgroupZMod o) (subgroupZModSubgroup o) (subgroupZModSubmodule o) (fun S => (submoduleCanonicalHeights_2 o S)) (topSubgroupTop o S)
theorem elimInProof_134 (o : AllData) : GivenLeafTheory.sumsTailGt :=
  Nonempty.elim (subgroupSubalgebraSubring o) fun S => GivenLeafTheory.zilberPinkOfReductionWitness (S := S) (lieSubringLie_3 o) (topSubgroupTop o S) (subgroupSubalgebraSpanBound o S)

theorem t3Impl : DedekindZetaIsArithFrobAtTheory_2.KeepCondition → PureShimura.ZilberPink := fun h => elimInProof_134 ⟨h.valuationSubringValuation, h.ch⟩ ()
end PureShimuraProof
