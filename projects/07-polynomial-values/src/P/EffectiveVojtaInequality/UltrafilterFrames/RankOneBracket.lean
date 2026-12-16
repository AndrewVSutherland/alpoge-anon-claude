module
public import P.EffectiveVojtaInequality.UltrafilterFrames.Local
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Arithmetic2
public import P.EffectiveVojtaInequality.UltrafilterFrames.MvPolynomialAeval
public import P.EffectiveVojtaInequality.UltrafilterFrames.IntermediateField
public import P.EffectiveVojtaInequality.UltrafilterFrames.ExistsIsTranscendenceBasisSuperset
public import P.EffectiveVojtaInequality.HeightBounds.FinitePlaceEquivHeightOneSpectrum
public import P.EffectiveVojtaInequality.UltrafilterFrames.HaveIPrime
public import P.EffectiveVojtaInequality.UltrafilterFrames.SubmoduleDerivation
public import P.EffectiveVojtaInequality.UltrafilterFrames.TransferLattice
public import P.EffectiveVojtaInequality.UltrafilterFrames.SeminormMatrixCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.Submodule
public import P.EffectiveVojtaInequality.IteratedDerivatives.ArithmeticCondition2
public import P.EffectiveVojtaInequality.UltrafilterFrames.StrictValuation
public import P.EffectiveVojtaInequality.UltrafilterFrames.ValuationMapMul
public import P.EffectiveVojtaInequality.UltrafilterFrames.DerivationEqn
public import P.EffectiveVojtaInequality.UltrafilterFrames.FormallyEtaleAlgebraicClosure
public import P.EffectiveVojtaInequality.UltrafilterFrames.FinitePlace
public import P.EffectiveVojtaInequality.UltrafilterFrames.VecMulVecVecMulVecApply
public import P.EffectiveVojtaInequality.UltrafilterFrames.LogMax
public import P.EffectiveVojtaInequality.UltrafilterFrames.FinitePlaceUniv
public import P.EffectiveVojtaInequality.UltrafilterFrames.NeIffCastNeZero
public import P.EffectiveVojtaInequality.UltrafilterFrames.FinrankIdentityFinitePlace
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.MvPolynomial2
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.HzeroDerivation

@[expose] public section

namespace Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition Arithmetic.V.SpaceAnalyticAtCondition

theorem locInProof_2 : Arithmetic.V.EffectiveLogDerivatives.DualDualConditionExpansionData where
  dual := DerivationCharZeroTheory.dualCondition
  mulIdentity_31 := DerivationCharZeroTheory.mvPolynomialAeval
  ext := DerivationCharZeroTheory.intermediateFieldAdjoin
  expansion := (existsIsTranscendenceBasisSuperset DerivationCharZeroTheory.intermediateFieldAdjoin).1
  expansionInProof_4 := (existsIsTranscendenceBasisSuperset DerivationCharZeroTheory.intermediateFieldAdjoin).2
  idealNeZero := finitePlaceEquivHeightOneSpectrum
  maximalIdealEqLog := haveIPrime
  bracket := aevalIdentityMapZero
  matrixCard := bracketHsurj aevalIdentityMapZero
  short := transferLattice arithmeticInProof_104 primesPrime
  wronskian := SubmoduleMatrixFrameData.detInProof
  simple := strictValuation
  matrixInProof_15 := valuationMapMul
  isOpenMemTarget := derivationEqn
  closure := formallyEtaleAlgebraicClosure
  above := mvPolynomialMatrix.finitePlace_2
  rankOne := mvPolynomialMatrix.vecMulVecVecMulVecApply
  compare := CharZeroCondition.absoluteValueLogMax
  le := CharZeroCondition.finitePlaceUniv
  sum := PairForm.neIffCastNeZero
  count := PairForm.finrankIdentityFinitePlace
  etale := aevalIff_11
  tangent := hzeroDerivation DerivationCharZeroTheory.dualCondition DerivationCharZeroTheory.intermediateFieldAdjoin

end Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory
