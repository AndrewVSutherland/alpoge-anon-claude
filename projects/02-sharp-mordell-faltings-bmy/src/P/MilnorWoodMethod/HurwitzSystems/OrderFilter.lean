import P.MilnorWoodMethod.BoundedCocycles.Filter
import P.MilnorWoodMethod.HurwitzSystems.UnfoldForAllData
import P.MilnorWoodMethod.HurwitzSystems.NullConditionForallCongr
import P.MilnorWoodMethod.HurwitzSystems.GenIdentityHhead
import P.MilnorWoodMethod.HurwitzSystems.HbasisInrComap
import P.MilnorWoodMethod.HurwitzSystems.KeyPerm
import P.MilnorWoodMethod.HurwitzSystems.HbasisInrFinRange
import P.MilnorWoodMethod.HurwitzSystems.LtOrGtOfNePowDistinct
import P.MilnorWoodMethod.HurwitzSystems.Hchain
import P.MilnorWoodMethod.HurwitzSystems.NormalFormBranch
import P.MilnorWoodMethod.HurwitzSystems.ClosedPerm
import P.MilnorWoodMethod.HurwitzSystems.ColPresentedGroup
import P.MilnorWoodMethod.HurwitzSystems.ColUniv
import P.MilnorWoodMethod.HurwitzSystems.PushNot
import P.MilnorWoodMethod.HurwitzSystems.ColGIdentity
import P.MilnorWoodMethod.HurwitzSystems.ISupSubmodule
import P.MilnorWoodMethod.HurwitzSystems.EpsilonCard
import P.MilnorWoodMethod.HurwitzSystems.CarrySubgroup
import P.MilnorWoodMethod.HurwitzSystems.HopenHanti

namespace Arithmetic.MilnorWood.TranspositionSystems

theorem filterInProof_2 : BirationalData where
  arithmeticCondition_4 := unfoldForAllData
  arithmeticCondition_13 := nullConditionForallCongr
  arithmeticCondition_48 := genIdentityHhead
  arithmeticCondition_26 := hbasisInrComap
  arithmeticCondition_139 := keyPerm
  least := hbasisInrFinRange
  chain := ltOrGtOfNePowDistinct
  arithmeticCondition_23 := hchainInProof
  heightOneSpectrumValuation_2 := normalFormBranch
  arithmeticCondition_12 := closedPerm
  arithmeticCondition_145 := colInProof
  fix := colUniv
  arithmeticCondition_70 := pushNotInProof_26
  arithmeticCondition_20 := colGIdentity
  twist := iSupSubmodule
  arithmeticCondition_116 := epsilonCard
  arithmeticCondition_22 := carrySubgroup
  arithmeticCondition_146 := hopenHanti

theorem orderFilter : CarryLiftFlatNormalFormData := normalFormBranch_2 Order.filterInProof_2 filterInProof_2

end Arithmetic.MilnorWood.TranspositionSystems
