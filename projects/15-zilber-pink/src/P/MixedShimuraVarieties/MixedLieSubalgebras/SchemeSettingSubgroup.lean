import P.MixedShimuraVarieties.MixedLieSubalgebras.InfDistCondition
import P.SiegelModularVarieties.ThetaSeriesAnalysis.SinhCond
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion

set_option autoImplicit false
namespace MixedShimuraBounds.AdjContDiffPiTheory
open MixedSiegelBounds.C SiegelOptimalBounds SiegelOptimalBounds.P

theorem schemeSettingSubgroup (schemeSetting : ExpSymExpCondition) (elimEqMonomial : IntermediateFieldInrInlCondition) (mvPolynomialSubring : SubmoduleNonnegativeCondition) (adj : OneTraceCondition) (casesOnInProof_4 : SubmoduleSubmoduleExtCondition) (schemeSettingLim : SubmoduleSymCondition_3) (ch : EqvSymCondition) (mvPolynomialEqT : CardAlgOfSizeCondition) (nz : subgroupInProof_19) (coe : TailGtPolynomialCondition)
    (rangeExacts : SubmoduleDenCondition_2) (degreeEqPow : SubmoduleCardCondition_2) (lim : SubringCharZeroCondition_2) : MixedShimuraBounds.C.ValuationConditionSubmoduleCondition_2 := fun g r a M b R valuationLtOne hb hr => by
  have intermediateFieldFrame : 65536 ≤ R := valuationLtOne.factorialBound.mono hb
  obtain ⟨I, i1Impl, i2Impl, L, Y, z, s, h1, h2, h3, h4, h5, h6Impl, h7⟩ := mulIdentity_830 schemeSetting elimEqMonomial mvPolynomialSubring adj casesOnInProof_4 schemeSettingLim ch mvPolynomialEqT nz coe rangeExacts degreeEqPow lim valuationLtOne hb hr
    (B := PureShimuraBounds.A 9 R) ((MixedShimuraBounds.ackBound_13 (by omega) (by omega)).trans (MixedShimuraBounds.monotoneIterateOfIdLeLtAckRightLe_2 (m := 1) (by norm_num) R))
  exact ⟨I, i1Impl, i2Impl, L, Y, z, s, h1, PureShimuraBounds.PolydiscPointCounting.LtAckRightAckMonoRightTheory.leRfl_10 h2 (by norm_num), h3, h4, h5,
    fun p hp => h6Impl p ⟨hp.1, p, hp, fun i j => by simp⟩, h7⟩

end MixedShimuraBounds.AdjContDiffPiTheory
