import P.MilnorWoodMethod.LaurentPlaneModels.MvPolynomialIdeal
import P.MilnorWoodMethod.LaurentPlaneModels.AndAssocHp
import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic
import P.MilnorWoodMethod.LaurentPlaneModels.SubmoduleIffIsAdmissible
import P.MilnorWoodMethod.GenericSimpleBranching.ColIdentityMemBallSelf
import P.MilnorWoodMethod.GenericSimpleBranching.AlgebraMapXSubCNeZero
import P.MilnorWoodMethod.FiberDiscriminants.DetIdentityHm
import P.MilnorWoodMethod.LaurentPlaneModels.EvalRingHomToRingHom
import P.MilnorWoodMethod.FiberDiscriminants.IdealMembershipHc
import P.MilnorWoodMethod.LaurentPlaneModels.Frames2
import P.MilnorWoodMethod.LaurentPlaneModels.ExistsSpaceCofinite
import P.MilnorWoodMethod.LaurentPlaneModels.HyLaurentSeries
import P.MilnorWoodMethod.GenericSimpleBranching.HgIsPoint2
import P.MilnorWoodMethod.LaurentPlaneModels.AevalIdentityMulMem
import P.MilnorWoodMethod.FiberDiscriminants.HNAeval
import P.MilnorWoodMethod.GenericSimpleBranching.StartHg
import P.MilnorWoodMethod.GenericSimpleBranching.ColIdentityHD
import P.MilnorWoodMethod.LaurentPlaneModels.EvalHz
import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic2
import P.MilnorWoodMethod.FiberDiscriminants.IsAlgClosedExistsPowNatEq
import P.MilnorWoodMethod.FiberDiscriminants.EvalDistinct2
import P.MilnorWoodMethod.LaurentPlaneModels.PowNeZeroInjective
import P.MilnorWoodMethod.GenericSimpleBranching.FiniteDimensionalExistsIs
import P.MilnorWoodMethod.GenericSimpleBranching.AbsurdRange2
import P.MilnorWoodMethod.GenericSimpleBranching.SingleIdentityHgood2

namespace Arithmetic.MilnorWood.PointedCurveAlgebra

theorem filterInProof_2 : BirationalData where
  leadingInProof := submoduleIffIsAdmissible
  leadingInProof_2 := idealMembershipHc
  toAlgebraSubtype := powNeZeroInjective
  avoid := hrankSubmodule
  degenerate := algebraMapXSubCNeZero_2
  leadingInProof_4 := evalHz
  arithmeticCondition_3 := hyInProof
  arithmeticCondition_6 := detIdentityHm
  lattice := aevalIdentityMulMem
  leading := hNAeval
  arithmeticCondition_16 := evalDistinct_20
  arithmeticCondition_18 := isAlgClosedExistsPowNatEq_5
  family := evalRingHomToRingHom
  arithmeticCondition_11 := haIsEmptyOrNonempty
  submoduleField_2 := existsSpaceCofinite
  leadingInProof_3 := andAssocHp
  arithmeticCondition_9 := colIdentityHD
  arithmeticCondition_25 := absurdRange_2
  mvPolynomialInProof_17 := finiteDimensionalExistsIs
  frames := framesInProof_4
  differentiableOnIdentity_2 := colIdentityMemBallSelf
  arithmeticCondition_28 := hCHg
  arithmeticCondition_30 := hgIsPoint
  filterTop := singleIdentityHgood

end Arithmetic.MilnorWood.PointedCurveAlgebra
