import P.IntegralShimuraModels.AutomorphicGradedModel.SubgroupZModModelCondition
import P.IntegralShimuraModels.AutomorphicGradedModel.ContainsSpecialLinearRationalPoint
import P.IntegralShimuraModels.AutomorphicGradedModel.BijRankOne
import P.IntegralShimuraModels.AutomorphicGradedModel.MatRelIndex
import P.IntegralShimuraModels.AutomorphicGradedModel.ArithmeticAction
import P.IntegralShimuraModels.AutomorphicGradedModel.MatrixEqCard
import P.PureShimuraVarieties.GaloisActionOnPoints.RTendstoUniformlyOn

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.ValuationAlgebraMapCondition
open PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof Matrix

theorem elimDistinct (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (addBound_3 : F.LieSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (lieClosure : F.LieClosureCondition)
    (mkHu : F.CardMvPolynomialCondition) (adjoinIffSubmodule : PureShimura.MBImpl.SubMembershipArithmeticAction_3) (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (wo : MonodromyFramework.SubringMatrixCondition) (wz : AdelicGaloisAction.MinpolyIdentityPderivDivisibility) (disjointCen : AdelicGaloisAction.SubringPderivDivisibilityCondition) (sl : AutomorphicForms.SubalgebraCastGtCondition) (du : F.SubringLinearIndependentCondition)
    (ixImpl : mvPolynomialInProof_2.OneCardCondition) (psImpl : mvPolynomialInProof_2.SubMembershipClosedCondition) (pc : AdelicGaloisAction.submoduleInProof_14) (hk : AdelicGaloisAction.YPairCondition) : AutomorphicModel.G.filterInProof_5 :=
  ⟨hc, ce, cn, addBound_2, minpolyIdentity, addBound_3, mulVecLinArithmeticAction, lieClosure, mkHu, adjoinIffSubmodule, a2, wo, wz, disjointCen, sl, du, ixImpl, psImpl, pc, hk⟩
theorem updateSelfUpdate (c : GaloisActionOnPoints.RCondition) (h : ∀ S, matrixInProof_3.PrimeValuationSubringCondition_2 S) : LieSubmoduleSubmoduleCondition_2.SubgroupZModLamCondition := fun D C => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : EvenAevalIdentityValuationData, S.C D = C := ⟨⟨Function.update (fun D => (c D).some) D C⟩, by simp⟩
  obtain ⟨N, inlInr_2, a⟩ := h S D D
  exact ⟨N, inlInr_2, fun p hp nd V _ lt => (a p hp nd ⟨V, lt⟩).2.1⟩
theorem subDepSInfLe (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition) (S : EvenAevalIdentityValuationData) : MulSemiringActionCarrier.ContainsSpecialLinearRationalPoint S := fun D c 𝔱 T o m b is => by
  have le : D.subDep c ≤ 𝔱 := sInf_le b.1.2
  have cm : D.FiniteDimensionalStarCondition c := ⟨b.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, a', hb, rfl⟩; exact (b.2.1 a).1 (le ha) a' (le hb))⟩
  obtain ⟨a, e, h, -⟩ := is.aevalIdentity_18
  obtain ⟨s, h⟩ := h (o.sec c)
  have t : matrixInProof_3.algebraicIndependentEqZero (D := D) (D' := D) 1 c = c := by rw [matrixInProof_3.algebraicIndependentEqZero, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
  rw [(o.sc c b.1.1).1, t] at h
  by_cases z : ∀ i, T.ev (o.sec c) (m.z i) = 0
  · exact ⟨_, (o.sc c b.1.1).1, fun i => z i ▸ zero_mem _⟩
  obtain ⟨i, n⟩ := not_forall.1 z
  refine ⟨(Units.mk0 _ n)⁻¹ • o.sec c, ((o.im.2 _ _).2 ⟨_, rfl⟩).symm.trans (o.sc c b.1.1).1, fun l => ?_⟩
  have := m.z1Impl l (Units.mk0 _ n)⁻¹ (o.sec c)
  simp only [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0] at this
  rw [this, inv_mul_eq_div, h l, h i, mul_div_mul_left _ _ (left_ne_zero_of_mul (h i ▸ n)), ← Finset.prod_div_distrib]
  exact prod_mem fun j _ => PureShimura.AdelicGaloisAction.ShimuraDatumOperations.existsSubfieldClosure auImpl lieClosure mkHu _ three_pos dvd_rfl cm _ _

end PureShimura.HeckeFrobenius.ValuationAlgebraMapCondition
