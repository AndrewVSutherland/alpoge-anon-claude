import P.MilnorWoodMethod.L2RiemannRoch.TopIdentity
import P.MilnorWoodMethod.L2RiemannRoch.DomRestrictHconn
import P.MilnorWoodMethod.L2RiemannRoch.CenterInvariant2
import P.MilnorWoodMethod.L2RiemannRoch.ZpowNonnegCauchyPowerSeries
import P.MilnorWoodMethod.L2RiemannRoch.ToAffinePoint
import P.MilnorWoodMethod.L2RiemannRoch.HcontCon
import P.MilnorWoodMethod.L2RiemannRoch.NatDegreeIdentity
import P.MilnorWoodMethod.L2RiemannRoch.EvalIdentityFilter
import P.MilnorWoodMethod.L2RiemannRoch.CenterInvariant
import P.MilnorWoodMethod.L2RiemannRoch.EvalIdentityFilter2
import P.MilnorWoodMethod.L2RiemannRoch.ZetaBlockDiagonalMul
import P.MilnorWoodMethod.L2RiemannRoch.OfRealDerivZpow
import P.MilnorWoodMethod.L2RiemannRoch.MulIdentity
import P.MilnorWoodMethod.L2RiemannRoch.PointwiseSubmodule2Shift
import P.MilnorWoodMethod.L2RiemannRoch.LeInductionHmono
import P.MilnorWoodMethod.L2RiemannRoch.TopIdentityLeRfl
import P.MilnorWoodMethod.L2RiemannRoch.SubmoduleShiftShift
import P.MilnorWoodMethod.L2RiemannRoch.PointwiseSubmodule
import P.MilnorWoodMethod.L2RiemannRoch.SliceOfReal
import P.MilnorWoodMethod.L2RiemannRoch.MeasurableSpaceBorel

namespace Arithmetic.MilnorWood.CountImpl

theorem filterInProof_2 : BirationalData where
  saturationInProof_5 := endRangeInProof
  saturationInProof_6 := measurableSpaceInProof
  lamDiscrHbHlift := hmonoFiniteDimensional
  countInProof_6 := hcardAevalIdentity
  saturation := submoduleShift
  saturationInProof_4 := arithmeticCount
  componentsInProof := hcardHcomp
  supIdentity_6 := measurableSpaceBorel
  intermediateFieldInProof_23 := pointwiseSubmodule_2
  saturationInProof_7 := satDiv
  pointCount := memInterIffMemPreimage
  saturationInProof_2 := evalIdentityFilter_2
  saturationInProof_3 := evalIdentityFilter
  separation := pointwiseSubmodule
  countInProof_2 := hcontFderivIdentity
  countInProof_4 := submoduleEnd
  saturationInProof_8 := hderivLiftKey
  countInProof_7 := hcontCon
  saturationInProof := topIdentityLeRfl
  adjunction := topIdentity_40

end Arithmetic.MilnorWood.CountImpl
