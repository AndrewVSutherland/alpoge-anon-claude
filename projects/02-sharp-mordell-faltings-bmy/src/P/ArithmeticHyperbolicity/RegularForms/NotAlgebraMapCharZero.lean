import P.ArithmeticHyperbolicity.RegularForms.CountEqn
import P.ArithmeticHyperbolicity.RegularForms.UnivIsOpen
import P.ArithmeticHyperbolicity.RegularForms.Model
import P.ArithmeticHyperbolicity.GeneralTypeModels.IntermediateFieldAdjoin
import P.ArithmeticHyperbolicity.RegularForms.Integrable
import P.ArithmeticHyperbolicity.RegularForms.HasLineDerivAtContDiffOn
import P.ArithmeticHyperbolicity.RegularForms.HasFDerivWithinAtFderiv
import P.ArithmeticHyperbolicity.RegularForms.SubringInProof257Field
import P.ArithmeticHyperbolicity.RegularForms.Arithmetic
import P.ArithmeticHyperbolicity.RegularForms.Isomorphic
import P.ArithmeticHyperbolicity.RegularForms.ExteriorPowerOfFinEmbEquiv
import P.ArithmeticHyperbolicity.RegularForms.HdiffExistsDerivationField
import P.ArithmeticHyperbolicity.RegularForms.ArithmeticSumCongr
import P.ArithmeticHyperbolicity.RegularForms.PermIteEqRightOfEqFalse
import P.ArithmeticHyperbolicity.RegularForms.MatrixCondition
import P.ArithmeticHyperbolicity.RegularForms.SingleIdentityFderiv
import P.ArithmeticHyperbolicity.RegularForms.HxAlgebraMap
import P.ArithmeticHyperbolicity.RegularForms.ReprFieldToIsTorsionFree
import P.ArithmeticHyperbolicity.RegularForms.ConsOMembership
import P.ArithmeticHyperbolicity.RegularForms.ExteriorAlgebraSumUnivOne
import P.ArithmeticHyperbolicity.RegularForms.DiscreteDependentLift
import P.ArithmeticHyperbolicity.RegularForms.SuccAboveAppend
import P.ArithmeticHyperbolicity.RegularForms.BoundedDegree
import P.ArithmeticHyperbolicity.RegularForms.DiteEqLeftOfEqTruePoly
import P.ArithmeticHyperbolicity.RegularForms.SmulNeZeroMulZero
import P.ArithmeticHyperbolicity.RegularForms.EvalDistinct
import P.ArithmeticHyperbolicity.RegularForms.MatrixIdentity
import P.ArithmeticHyperbolicity.RegularForms.ContDiffWithinAt
import P.ArithmeticHyperbolicity.RegularForms.HcHcont
import P.ArithmeticHyperbolicity.RegularForms.PointOneNeZero
import P.ArithmeticHyperbolicity.RegularForms.UnfoldHD
import P.ArithmeticHyperbolicity.RegularForms.PartitionDual
import P.ArithmeticHyperbolicity.RegularForms.CardIdentity
import P.ArithmeticHyperbolicity.RegularForms.HDSmoothHypersurfacesMapEval
import P.ArithmeticHyperbolicity.RegularForms.ValuationSubringAlgebraMap
import P.ArithmeticHyperbolicity.RegularForms.TrdegDual
import P.ArithmeticHyperbolicity.RegularForms.ProjectGerm
import P.ArithmeticHyperbolicity.RegularForms.CharZeroAlgebraMap
import P.ArithmeticHyperbolicity.RegularForms.WedgeDecompose
import P.ArithmeticHyperbolicity.RegularForms.LabMulMem
import P.ArithmeticHyperbolicity.RegularForms.CentreCharZero
import P.ArithmeticHyperbolicity.RegularForms.CharZeroAlgebraMap2

open Arithmetic.V.SchemeSetting Arithmetic.GeneralTypeModels

namespace Arithmetic.RegularForms

theorem existsLift : SectionsConesFramesSeparatesData where
  monomial := logBaseCondition
  equations := countEqn
  differentials := GeneralTypeModels.existsLift.differentials
  parameters := isNoetherianRingChart
  trdeg := isAlgebraicIntermediateField_9
  centre := existsMaxImageUniv
  discrete := localRingChart
  qMemAlgebraMap := projectiveVarietiesMap_2 smoothEtaleChart_2 GeneralTypeModels.existsLift.baseFieldInProof_2 isFractionRingFiniteType
  dependent := mvPolynomialTotalDegree_3
  idealEqZero := supportDegree_2
  implicitInProof := unfoldLab
  integralExistsLift_2 := integralExistsLift_2
  integralExistsLift_3 := integralExistsLift_3
  integralExistsLift_4 := integralExistsLift_4

theorem filterInProof_2 : BirationalData where
  implicitInProof_6 := integrableInProof_7
  parts := continuousOnIntegrable
  change := hasFDerivWithinAtFderiv
  hEqInProof_9 := subringInProof_257
  partition := arithmeticInProof_82
  implicit := hsurjContDiffOn
  submonoidCondition_2 := algebraMapCharZeroMap
  dual := hdiffExistsDerivation
  arithmeticCondition_49 := arithmeticSumCongr
  implicitInProof_5 := consMapSum
  transport := matrixCondition_19
  extend := singleIdentityFderiv
  embed := hxAlgebraMap
  polynomialMvPolynomial_8 := charZeroRingHomMap
  arithmeticCondition_104 := consOMembership
  split := localInProof_3
  residueField := discreteDependent
  residue := zeroLeOneOneBound
  bounded := boundedDegree_27
  dualInProof_4 := stalkClosedPointToInProof
  scale := smulNeZeroMulZero
  implicitInProof_2 := arithmeticRep_2
  dualInProof_10 := equationsImplicit
  mvPolynomialDomain := contDiffWithinAtInProof
  transition := hcHcont
  hFderivIdentity := pointOneNeZero
  overlap := unfoldHD
  arithmeticCondition_140 := partitionDual
  integralExistsLift_6 := trdegDual_2
  root := hDSmoothHypersurfacesMap
  implicitInProof_4 := valuationSubringAlgebraMap_4
  wedge := trdegDual
  decompose := projectGerm
  integralExistsLift_5 := charZeroAlgebraMap_5
  smoothHypersurfacesExplicitBounds := baseInProof_8
  implicitInProof_3 := labMulMem
  integralExistsLift_8 := centreCharZero
  integralExistsLift_10 := charZeroAlgebraMap_3

theorem integralExistsLift_6 : ModelValuationSubringCondition_5 := (integralInProof_4 existsLift filterInProof_2).1

theorem integralExistsLift_5 : ModelValuationSubringCondition_4 := (integralInProof_4 existsLift filterInProof_2).2.1

theorem smoothHypersurfacesExplicitBounds : MvPolynomialIsHomogeneousCondition_6 := (integralInProof_4 existsLift filterInProof_2).2.2.1

theorem integralExistsLift_8 : ModelCondition_5 := (integralInProof_4 existsLift filterInProof_2).2.2.2.1

theorem integralExistsLift_10 : ModelIndependentRatiosCondition := (integralInProof_4 existsLift filterInProof_2).2.2.2.2

theorem notAlgebraMapCharZero (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : Model L K)
    (Δ : ModelCountSizeEqnData X) (n : ℕ) (hΔ : HasTrdegWeightCondition Δ n) (F : Type) [Field F] [NumberField F] [Algebra F L]
    (S : Finset (NumberField.FinitePlace F)) (h : IsDense X {y | AlgebraMapCountCondition_2 Δ S y}) :
    ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : _), IndependentRatiosPrimeSpectrum_2 Δ n m ω f :=
  have := (algebraMap L ℂ).charZero
  (integralExistsLift_8 L K X Δ n hΔ).1 ((integralExistsLift_7 L K X Δ n hΔ).1 F S h)

end Arithmetic.RegularForms
