import P.EffectiveVojtaInequality.UltrafilterFrames.BallEtaleSizedIteratesData
import P.AbcRelativeForms.TaylorHenselLifting.AbcStatementSharpInequalityAll
import P.EffectiveVojtaInequality.UltrafilterFrames.HaveIPrime
import P.EffectiveVojtaInequality.UltrafilterFrames.TransferLattice
import P.EffectiveVojtaInequality.UltrafilterFrames.SubmoduleDerivation
import P.EffectiveVojtaInequality.UltrafilterFrames.SeminormMatrixCondition
import P.EffectiveVojtaInequality.UltrafilterFrames.Submodule
import P.EffectiveVojtaInequality.FunctionFieldDerivations.Arithmetic2
import P.EffectiveVojtaInequality.UltrafilterFrames.FormallyEtaleAlgebraicClosure
import P.ArithmeticVariants.EtaleCoordinateSystems.HxEval

namespace Arithmetic.V.SharpForm
open Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.GrowthSteps Arithmetic.Variants.Toolkit

theorem locInProof_2 : DualDualConditionExpansionData :=
  have s := UniformEffectiveAlgebra.bGtHeight arithmeticInProof_17
  { maximalIdealEqLog := PlaceDeterminants.haveIPrime
    short := PlaceDeterminants.transferLattice PlaceDeterminants.arithmeticInProof_104 PlaceDeterminants.primesPrime
    bracket := PlaceDeterminants.aevalIdentityMapZero
    matrixCard := PlaceDeterminants.bracketHsurj PlaceDeterminants.aevalIdentityMapZero
    mulIdentity_31 := DerivationCharZeroTheory.dualCondition
    ext := DerivationCharZeroTheory.intermediateFieldAdjoin
    closure := SpaceAnalyticAtCondition.formallyEtaleAlgebraicClosure
    lift := EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.hdownHliftIdealSpan
    cut := EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.hxEval
    arithmeticInProof := arithmeticInProof_17
    parameters := fun a => parametersBGt s a 0
    factor := fun a => s.factor a _ _ (bGtPowLePowRight (i := 1) (j := 2) s.bGt) (bGtSuccPos s a s.root 0)
      (bGtSuccPos s a s.height 0)
    submoduleLeSum := One.integerSimpleLeRfl }

end Arithmetic.V.SharpForm
