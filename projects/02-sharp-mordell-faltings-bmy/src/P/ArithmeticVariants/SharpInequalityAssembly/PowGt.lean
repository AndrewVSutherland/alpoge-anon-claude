import P.ArithmeticVariants.SharpInequalityAssembly.IntegerSimpleRootIffGateData
import P.ArithmeticVariants.SharpInequalityAssembly.ExistsEquivFinRange
import P.ArithmeticVariants.SharpInequalityAssembly.MvPolynomial2
import P.ArithmeticVariants.SharpInequalityAssembly.HlocNoethHzero
import P.ArithmeticVariants.SharpInequalityAssembly.MvPolynomial
import P.ArithmeticVariants.SharpInequalityAssembly.BaseChangeToAffine
import P.ArithmeticVariants.EffectiveNumberFieldBounds.ArithmeticLiftCondition
import P.ArithmeticVariants.SharpInequalityAssembly.HstepDen
import P.ArithmeticVariants.GrowthSteps.ArithmeticVariants
import P.ArithmeticVariants.ParameterDependence.ArithmeticVariants
import P.ArithmeticVariants.SharpInequalityAssembly.FinrankFinrankPos
import P.ArithmeticVariants.GrowthSteps.HstepHsizeInlUniv2
import P.ArithmeticVariants.GrowthSteps.HstepHcoordHcoordHspan

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps

theorem linearArithmetic : LinearRelationZerosFramesData where
  linear := Arithmetic.PolynomialElimination.existsEquivFinRange
  relation := Arithmetic.PolynomialElimination.systemInProof
  zeros := Arithmetic.PolynomialElimination.hlocNoethHzero
  rank := Arithmetic.PolynomialElimination.boundedDegreeMvPolynomial_14
  small := AlgebraicClosureTotalDegreePowTheory.arithmeticLiftCondition
  transfer := Arithmetic.PolynomialElimination.oneBoundBoundedDegree
  degree := hstepDen
  witness := arithmeticVariants_14
  explicitConstantsForm := arithmeticVariants_11
  traces := finrankFinrankPos_30
  fderivIdentity_2 := hstepHsizeInlUniv
  fields := hstepHcoordHcoordHspan

theorem powGt_99 (s : BGtHeightRootFramesData) (a : ℕ) (lift : EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.CharZeroPointCondition)
    (minpoly : SizeCalculus.MvPolynomialAlgebraicIndependent_2) (place : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_14) (mulIdentity_31 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5)
    (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) : NumberFieldCardCondition_3 a (existsLogCard a 9) fun g => 2 ^ existsLogCard a 9 g :=
  powGt_62 s a linearArithmetic lift minpoly place mulIdentity_31 ext

end Arithmetic.Variants.Toolkit.ParameterDependence
