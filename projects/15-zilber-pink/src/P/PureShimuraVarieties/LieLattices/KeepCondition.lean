import P.PureShimuraVarieties.LieLattices.SubComapBoundInfLeDepData
import P.PureShimuraVarieties.LieLattices.UY

set_option autoImplicit false
namespace GivenLeafTheory

structure KeepCondition : Prop where
  aMemIntermediateField : PureShimura.SubComapBoundInfLeDepData
  st : PureShimura.BaseSubalgebraCondition
  fixedFieldMemIcc : PureShimura.NumberFieldSubmoduleCondition
  alg : PureShimura.CharZeroFamCondition
  base : PureShimura.SubringBaseCondition
  as : PureShimura.SequenceOfBlowupsCondition
  fpImpl : PureShimura.TorCondition
  count : PureShimura.IsAlgClosedIdealCondition

end GivenLeafTheory
