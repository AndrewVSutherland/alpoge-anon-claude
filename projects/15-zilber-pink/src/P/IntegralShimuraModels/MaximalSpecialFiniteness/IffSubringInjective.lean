import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixCondition
import P.IntegralShimuraModels.AutomorphicGradedModel.ArithmeticAction
import P.IntegralShimuraModels.MaximalSpecialFiniteness.AwayMapLocalization
set_option autoImplicit false
namespace PureShimura.HeckeFrobenius.ValuationMapSumLtTheory
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions

theorem iffSubringInjective : SubringFullConditionCondition := fun T m V _ _ A A' l ⟨le, e⟩ a b => by
  have l' : m.subringInProof A' := ⟨l.1, l.2.1, l.2.2⟩
  refine ⟨m.topBound b, fun c hc s hs => localizationAwayMap_2 _ (fun f h => m.valuationBound_12.2 ((m.valuationBound_12.1 h).imp_left fun u g v => u g (a v))) le
    (fun x h hx => m.valuationBound_12.2 ⟨fun g u => hx (T.ρ g).toRingEquiv (fun y k => ⟨l'.adjoinLeSubmodule V (b u) k, ?_⟩) fun y k => (m.valuationBound_12.1 k).1 g u,
      (m.valuationBound_12.1 h).2⟩) s (e c hc s hs)⟩
  rw [show (T.ρ g).toRingEquiv.symm y = T.ρ g⁻¹ y from (RingEquiv.symm_apply_eq _).2 (fIdentity_3 g y).symm]
  exact l'.adjoinLeSubmodule V (inv_mem (b u)) k

end PureShimura.HeckeFrobenius.ValuationMapSumLtTheory
