import P.MilnorWoodMethod.BoundedCocycles.Filter
import P.MilnorWoodMethod.HurwitzSystems.UnfoldForAllData
import P.MilnorWoodMethod.HurwitzSystems.NullConditionForallCongr
import P.MilnorWoodMethod.HurwitzSystems.GenIdentityHhead
import P.MilnorWoodMethod.HurwitzSystems.HbasisInrComap
import P.MilnorWoodMethod.HurwitzSystems.HbasisInrFinRange
import P.MilnorWoodMethod.HurwitzSystems.LtOrGtOfNePowDistinct
import P.MilnorWoodMethod.HurwitzSystems.Hchain
import P.MilnorWoodMethod.HurwitzSystems.NormalFormBranch
import P.MilnorWoodMethod.HurwitzSystems.ColGIdentity
import P.MilnorWoodMethod.HurwitzSystems.CarrySubgroup
import P.MilnorWoodMethod.HurwitzSystems.ClosedPerm
import P.MilnorWoodMethod.HurwitzSystems.ColPresentedGroup
import P.MilnorWoodMethod.HurwitzSystems.ColUniv
import P.MilnorWoodMethod.HurwitzSystems.GenFilterMap
import P.MilnorWoodMethod.HurwitzSystems.MinimalPeriodChain
import P.MilnorWoodMethod.HurwitzSystems.EraseUnfold
import P.MilnorWoodMethod.HurwitzSystems.GenOrder
import P.MilnorWoodMethod.HurwitzSystems.EraseFIdentity
import P.MilnorWoodMethod.HurwitzSystems.ChainPush
import P.MilnorWoodMethod.HurwitzSystems.ColHmono
import P.MilnorWoodMethod.HurwitzSystems.HmonomialKey
import P.MilnorWoodMethod.HurwitzSystems.ChainCard
import P.MilnorWoodMethod.HurwitzSystems.HopenHanti2

namespace Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
open TranspositionSystems

theorem filterInProof_2 : BirationalData where
  erase := genFilterMap
  eraseInProof_5 := minimalPeriodChain
  eraseInProof_7 := eraseUnfold
  eraseInProof_8 := genOrder
  eraseInProof_6 := eraseFIdentity
  eraseInProof_15 := chainPush
  eraseInProof_4 := colHmono
  eraseInProof_3 := hmonomialKey
  eraseInProof_12 := chainCard
  eraseInProof_9 := hopenHanti_2

theorem transpositionSystemFacts : OrderNormalFormInputs := by
  have o := Order.filterInProof_2
  have normalForm := o.normalForm
  have branch := o.branch normalForm
  have normalFormInProof_3 := o.normalFormInProof_3 normalForm branch (o.algebraMapMembership_9 normalForm branch)
  have normalFormInProof_9 := o.normalFormInProof_9 normalForm branch
  have normalFormInProof := o.normalFormInProof
  have arithmeticCondition_4 := TranspositionSystems.unfoldForAllData normalForm
  have arithmeticCondition_13 := TranspositionSystems.nullConditionForallCongr arithmeticCondition_4
  have arithmeticCondition_48 := TranspositionSystems.genIdentityHhead normalForm branch normalFormInProof_9 arithmeticCondition_4
  have arithmeticCondition_26 := TranspositionSystems.hbasisInrComap normalForm branch normalFormInProof arithmeticCondition_4 arithmeticCondition_48
  have least := TranspositionSystems.hbasisInrFinRange normalForm branch arithmeticCondition_4
  have chain := TranspositionSystems.ltOrGtOfNePowDistinct normalForm branch normalFormInProof_3 arithmeticCondition_4 least
  have arithmeticCondition_23 := TranspositionSystems.hchainInProof normalFormInProof_3 arithmeticCondition_4 chain
  have heightOneSpectrumValuation_2 := TranspositionSystems.normalFormBranch normalForm branch arithmeticCondition_4 least
  have arithmeticCondition_20 := TranspositionSystems.colGIdentity normalForm branch normalFormInProof_3 arithmeticCondition_4 chain
  have arithmeticCondition_22 := TranspositionSystems.carrySubgroup normalForm arithmeticCondition_4 arithmeticCondition_13
  exact ⟨normalForm, branch, normalFormInProof_3, o.normalFormInProof_4 o.starCondition, normalFormInProof, o.normalFormInProof_2, arithmeticCondition_4, arithmeticCondition_13,
    arithmeticCondition_26, chain, arithmeticCondition_23, heightOneSpectrumValuation_2, arithmeticCondition_20, arithmeticCondition_22⟩

theorem filterTop_3 : EraseEraseData := filterInProof_2.top transpositionSystemFacts

theorem orderFilter : CarryLiftFlatNormalFormData where
  cardEqPos := transpositionSystemFacts.arithmeticCondition_4
  carry := transpositionSystemFacts.arithmeticCondition_13
  lift d V _ _ ε π φ ε' h hd hf := filterTop_3.eraseInProof_3 d V ε π φ ε' h hf fun i hi => absurd hi (hd i)
  arithmeticCondition_12 := closedPerm transpositionSystemFacts.normalForm transpositionSystemFacts.branch transpositionSystemFacts.arithmeticCondition_4 transpositionSystemFacts.chain transpositionSystemFacts.heightOneSpectrumValuation_2
  flat := colInProof transpositionSystemFacts.arithmeticCondition_4 transpositionSystemFacts.arithmeticCondition_13 transpositionSystemFacts.chain
  fix := colUniv transpositionSystemFacts.normalForm transpositionSystemFacts.branch transpositionSystemFacts.arithmeticCondition_4 transpositionSystemFacts.chain transpositionSystemFacts.heightOneSpectrumValuation_2
  twist d V _ _ ε m col φ l _ := filterTop_3.eraseInProof_4 d V ε m col φ l
  group d V _ _ ε v h := filterTop_3.eraseInProof_9 d V ε v h.2

end Arithmetic.MilnorWood.MarkedCurves.TranspositionSystemsProof
