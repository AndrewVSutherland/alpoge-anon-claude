import P.MixedShimuraVarieties.JacobiForms.ValuationConditionSubgroupCondition
import P.MixedShimuraVarieties.JacobiForms.MvPowerSeries
import P.MixedShimuraVarieties.JacobiForms.LieBack
import P.MixedShimuraVarieties.JacobiForms.CenterInvariant

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (submoduleAddSubmonoid g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}

theorem divisorsImageSubgroup (H : LstSubgroupCondition) (st : SubgroupOverCondition) (polynomialMvPolynomial : MatrixPosSemidefCondition) (sizeInProof : LieIntegralBoundCondition) (b1Impl : B1Impl) (hb : MBImpl) (generalPositionGt : SurjectiveDenSubgroupCondition) : ValuationConditionSubgroupCondition_2 H := by
  intro g n M c 𝒯 G D Γ h hh
  obtain ⟨f, hf, e⟩ := divisorsImage.aevalIdentityIffSubgroup H st polynomialMvPolynomial b1Impl generalPositionGt G (hb g _ M c 𝒯 G) D (Γ := Γ) (subgroupInProof_15 := subgroupInProof_15 H Γ n) (fun _ a => a.1.1)
    (fun γ₀ a x => by simpa only [Int.cast_zero, zero_smul] using existsSingle_2 (n := n) H a x) hh
  refine ⟨f, hf, fun p hp => (e p hp).trans (exists_congr fun γ => and_congr_right fun a => ?_)⟩
  obtain ⟨x, t, k⟩ := aevalIdentityEqArithmeticAction H generalPositionGt a hp
  have m := (addEqP H generalPositionGt hp).1
  exact (evalIff_2 hh ((subgroupIff H sizeInProof D (H.aevalMemO a.1.1 m) (addEqP H generalPositionGt x).1).2 ⟨1, one_mem _, t, by
    rw [colIdentityMemValuationSubring.arithmeticActionEqEval H.l2Impl, k, arithmeticActionIdentity_72 H a.1.1 m]⟩)).symm

theorem pairIdentitySubmoduleMatrix (pairIdentity : CoefficientNormConjData) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (lieInProof_5 : IsSymmSubDepCondition) (modelInProof_4 : LieSubmoduleSubmoduleCondition_7)
    (modelInProof_8 : IsOpenIsConnectedCondition_5) (tr : BijOnClosedCondition) (b1Impl : B1Impl) (go : SubMembershipValuationCondition) (hb : MBImpl) (mu' : SubIsSymmCondition_2) (fderivGt : SubringMonomialIsOfFinAdCondition) (al : SubringSpecCondition) (subringInProof_18 : ValuationConditionDifferentiableOn) : ForAllDataCondition_2 :=
  have H : LstSubgroupCondition := ⟨pairIdentity.coeffX, pairIdentity.submoduleMatrix_17, m1, prodEqMul, maxLeMaxRightMap, modelInProof⟩
  inlInrDepGt H (surjectiveInProof_11 pairIdentity.coeffX) sizeInProof pairIdentity modelInProof_3 tr b1Impl go hb mu' fderivGt al subringInProof_18 (filterPairIdentity pairIdentity m1 prodEqMul maxLeMaxRightMap modelInProof sizeInProof modelInProof_3 lieInProof_5 modelInProof_4 modelInProof_8 b1Impl hb)
    (divisorsImageSubgroup H pairIdentity.conjInProof_15 pairIdentity.conjInProof_27 sizeInProof b1Impl hb (surjectiveInProof_11 pairIdentity.coeffX))

end OptimalSubvarieties.JacobiForms
