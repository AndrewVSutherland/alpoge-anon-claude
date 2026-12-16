import P.TranscendenceValuations.ProjectiveEndomorphisms.ContainsSpecialLinear
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveLine
set_option autoImplicit false

namespace EffectiveElimination
open Arithmetic Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.Variants Arithmetic.Variants.Toolkit

theorem fromBlocksIdentity : MvPolynomialBoundedDegreeCondition := boundedDegree_2
theorem uNeFinrank : PolynomialElimination.CharZeroIsAlgClosedCondition_29 := PolynomialElimination.boundedDegreeMvPolynomial_14 PointsImpl.mvPolynomialEqD
theorem small : PolynomialElimination.EtaleCoordinatesDerivationCondition_2 := ParameterDependence.AlgebraicClosureTotalDegreePowTheory.arithmeticLiftCondition uNeFinrank
theorem factorRoot : EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.CharZeroPointCondition := EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.hdownHliftIdealSpan
theorem valuationEqAlgebraMap (a : ℕ) : NumberFieldMvPolynomialCondition_21 a (existsLogCard a 2) :=
  have s := UniformEffectiveAlgebra.bGtHeight arithmeticInProof_17
  s.factor a _ _ (bGtPowLePowRight (i := 1) arithmeticInProof_17) (bGtSuccPos s a s.root 0) (bGtSuccPos s a s.height 0)
theorem adjoinRootMaximalIdeal : PointsImpl.MvPolynomialCardCondition_8 fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 := ProjectiveLineBounds.powGt_10

end EffectiveElimination
