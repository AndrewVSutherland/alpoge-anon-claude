import P.DiophantineApplications.DirectionalValuations.Local

namespace Arithmetic.FourTermEighthPowers
open Arithmetic.PadicValuationGraphs

def ChoiceCondition_2 : Prop := Choice → ForAllDataValuationIdentityCondition → SubmonoidEndPlaceCondition → SubmonoidEndCondition_2 → TopPermConditionCondition → ValuationBoundUltrafilterCarrier → AddSubgroupSubmoduleCondition → IsAlgClosedCharZeroCondition_11 → SubWordMatrixWordData

theorem localInProof_10 (r : ValuationSubmonoidCondition) (c : ChoiceCondition) (t : AlgPlaceMaxCondition) (h1 : submoduleInProof_22 ForAllDataMaxCondition) (h2 : submoduleInProof_22 ForAllDataCondition_5) (h3 : ForAllDataValuationIdentityCondition)
    (h4 : SubmonoidEndPlaceCondition) (h5 : SubmonoidEndCondition_2) (h6Impl : submoduleInProof_22 SubalgebraPrimeSpectrumCondition_2) (h7 : submoduleInProof_22 ForAllDataTopCondition_2) (h8Impl : submoduleInProof_22 ForAllDataTopCondition) (h9Impl : submoduleInProof_22 ForAllDataFlatCondition)
    (h10Impl : submoduleInProof_22 ValuationBoundUltrafilterCarrier) (depInProof_131 : AddSubgroupSubmoduleCondition) (h11Impl : submoduleInProof_22 IsAlgClosedCharZeroCondition_11) (depCondition_6 : submoduleInProof_22 PointImpl) (g1 : ChoicePermConditionCondition) (g2 : PlaceMaxPermConditionCondition)
    (continuousLinearMapInProof : ChoiceCondition_2) (subgroupInProof_2 : FrameGenusCondition) (liftExistsNatGe : AbcStatementRelativeInequalityAt) : LocalImpl :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  liftExistsNatGe subgroupInProof_2 (g2 c t h3 h4 h5 e (h6Impl r c t) (h7 r c t) (h8Impl r c t) (h9Impl r c t))
    (continuousLinearMapInProof c h3 h4 h5 e (h10Impl r c t) depInProof_131 (h11Impl r c t)) (depCondition_6 r c t)

end Arithmetic.FourTermEighthPowers
