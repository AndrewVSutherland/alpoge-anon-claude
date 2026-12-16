import P.EffectiveVojtaInequality.HeightBounds.AbcStatement
import P.EffectiveVojtaInequality.HeightBounds.SumCongrSystem

namespace Arithmetic

open V V.UltrafilterLogDerivatives V.UltrafilterLogDerivatives.mvPolynomialMatrix V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition in
theorem V.addGt_186 (d : ℕ) : PairNumberFieldCondition_2 {d} fun C L => L + C :=
  logHcard comapSubmoduleIdentity_7.1 dualInProof_4 CharZeroCondition.sumBoundUniv CharZeroCondition.finCasesLogHeight CharZeroCondition.finitePlaceUniv
    (ambientValues comapSubmoduleIdentity_7.1 dualInProof_4 (mvPolynomialAeval_14 dualInProof_4) (rootValues finrankFinrankPos_2 dualInProof_4)
      (dualLiftInProof DerivationCharZeroTheory.dualCondition DerivationCharZeroTheory.intermediateFieldAdjoin comapSubmoduleIdentity_7.2.1)
      (dualConstants_2 DerivationCharZeroTheory.dualCondition DerivationCharZeroTheory.intermediateFieldAdjoin adjoinRange_5 DerivationCharZeroTheory.arithmeticInProof_78
        CharZeroCondition.absoluteValueLogMax) (hmainToAlgHom SpaceAnalyticAtCondition.dualLiftStrictValuation.2)
      (liftCondition_78 dualInProof_4 DerivationCharZeroTheory.intermediateFieldAdjoin (PlaceDeterminants.valDual_2 comapSubmoduleIdentity_7.2.1)
        (UltrafilterLogDerivatives.dualDualCondition (V.evalDistinctElim.mono (Set.subset_univ _))))
      (hcompHspan finitePlace_2 vecMulVecVecMulVecApply)) d

theorem addGt_194 : IsWeightedHomogeneousLogHeightTheory.PderivCondition := fun d => V.PderivCondition.existsKeyMvPolynomial (V.addGt_186 d)

end Arithmetic
