module
public import P.GaloisGaussianGeometry.BaseGeometryExistence.SectionsConesFramesSeparatesData
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.NeZeroLogCondition
public import P.LogMeasureWeights.LatticeResidueCounting.NotNonemptyIffEqEmptySumEmpty2
public import P.GaloisPrimeEstimates.TentProfiles.LamHceil2
public import P.GaloisPrimeEstimates.PrimeFamilies.SqSqrt
public import P.GaloisPrimeEstimates.TentProfiles.HCdefLeRfl2
public import P.GaloisPrimeEstimates.PrimeFamilies.LamNon2
public import P.GaloisPrimeEstimates.ScaleParameters.CardBound
public import P.GaloisPrimeEstimates.QuantitativeStep.QuantitativeMax
public import P.BoxTileEstimates.TiledBoxFamilies.PowBoundMax
public import P.GaloisPrimeEstimates.ArithmeticDegree.Quantitative2
public import P.GaloisPrimeEstimates.DepthProfiles.UnfoldIsLittleOLogRpowRpowAtTop
public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.AtTopGeLog
public import P.GaloisPrimeEstimates.ChebyshevLaplaceTransforms.RiemannZetaZeroRiemannHypothesis

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

theorem riemannHypothesis_3 (stepsInProof : NeZeroLogCondition_2) (hI : SectionsConesFramesSeparatesData) : RiemannHypothesis := by
  have squarefreeCondition_2 : LamNeZeroCondition := lamInProof_24 stepsInProof
  have hStepIdentity_2 : NeZeroLogCondition := hCdefLeRfl squarefreeCondition_2
  have hZModIdentity_10 : NeZeroMeasurableConditionCondition := coefficientNormInProof_9 (lamNon hStepIdentity_2)
  have hRootInProof_8 : AlgebraMapLogCondition := quantitativeMax hStepIdentity_2 (sqSqrt squarefreeCondition_2) squarefreeCondition_2
  refine riemannHypothesis_2 fun δ _ hδ => logFilterUpwards (by linarith) ?_
  exact unfoldIsLittleOLogRpowRpowAtTop (arithDegree_4 hI) hZModIdentity_10 hRootInProof_8 (powBoundMax hZModIdentity_10) (quantitativeInProof_9 hZModIdentity_10) δ hδ

theorem riemannHypothesis (hI : SectionsConesFramesSeparatesData) : RiemannHypothesis :=
  riemannHypothesis_3 notNonemptyIffEqEmptySumEmpty hI

end ZeroFreeHalfPlane
