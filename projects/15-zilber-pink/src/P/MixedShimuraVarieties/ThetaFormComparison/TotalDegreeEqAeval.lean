import P.MixedShimuraVarieties.ThetaFormComparison.SubringContainsSpecialLinear
import P.SiegelModularVarieties.SiegelSpaceAction.SubringMap
import P.MixedShimuraVarieties.MixedShimuraData.ZMembership

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.commuteInProof
open Matrix Complex MvPolynomial PureShimura MixedShimura MixedShimura.ModelSequenceOfBlowupsCondition SubmoduleFinAttributeCandData
open OptimalSubvarieties (co)
open OptimalSubvarieties.UniformizingMaps (elimCard_4 elimCard_2)

theorem totalDegreeEqAeval_2 (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (d : SubMembershipIsFormCondition) (t : BaseVarSubMembershipCondition) (lc : IsCompactSubgroupCondition) (cut : SubringContainsSpecialLinear) : PolynomialNatDegreeCondition := by
  classical
  intro g r M B κ _ θ c hMinpolyIdentityPar hBaseInProof_4 𝒯 l x Δ k u M0 M3Impl valuationLtOne b finsuppAntidiagIffDegree finrankEqProd mvPolynomialInProof_9 fb mvPolynomialInProof analyticAtGtPolynomial hb p m u0
  obtain ⟨G, Φ, π, idealIdentity⟩ := aMemIntermediateField a y d t lc (subringInProof_19 a).j2Impl M0 M3Impl finrankEqProd
  obtain ⟨c₀, 𝒰, c0, evalIdentity_4, un⟩ := valuationIdentity_2 a y (subringInProof_19 a) M0 valuationLtOne b finsuppAntidiagIffDegree (idealIdentity.im.2 m)
  obtain ⟨U, o⟩ := un _ G Φ π idealIdentity mvPolynomialInProof_9
  have hAnalyticOnNhdGt : ∀ c, AnalyticOnNhd ℂ (fun v => intermediateFieldIdentity (co M) θ (Φ v) c) G.X := fun k v m => ((o.analyticAtGtPolynomial v m).1 k.1).mul ((o.analyticAtGtPolynomial v m).2 k.2)
  have n0 := finsuppAntidiagIffDegree.ne p (idealIdentity.im.2 m)
  obtain ⟨oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨o.om, o.x, o.evalIdentity_18, o.conn⟩
  clear o un finrankEqProd
  generalize intermediateFieldIdentity (co M) θ = Θ at *
  generalize submoduleSubmodule l x = W at *
  have i : ∀ v ∈ G.X, Φ v ∈ W := fun v m => idealIdentity.im.1.le ⟨v, m, rfl⟩
  have key : ∀ k u, AnalyticOnNhd ℂ (fun v => u (Φ v)) G.X → CoeffWeightedHomogeneousComponent W Θ k u → SubringLamCondition W Θ (∏ c ∈ 𝒰, X c) k u := fun k u analyticAtGtPolynomial hb =>
    ⟨hb, zMembership_4 (existsAddSubgroup a) idealIdentity c0 m evalIdentity_4 oneMemPow powBoundInProof oneBound mulBoundInProof_4 hAnalyticOnNhdGt analyticAtGtPolynomial hb.1 hb.2 elimIff_5⟩
  refine cut _ _ _ _ _ _ _ _ _ fb m (by simpa only [map_prod, eval_X] using evalIdentity_4.2) n0 mvPolynomialInProof (fun c => key 1 _ (hAnalyticOnNhdGt c) ⟨fun _ _ _ _ s e => by simp [e], 1,
    fun x _ => by simpa using norm_le_pi_norm (Θ x) c⟩) (fun L h => key k _ (fun v m => (analyticAtGtPolynomial _ Φ v (idealIdentity.analyticAtGtPolynomial v m).1
      ((G.op.eventually_mem m).mono i)).add (OptimalSubvarieties.UniformizingMaps.P.analyticAtGtMvPolynomial_2 (analyticAt_pi_iff.2 fun c => hAnalyticOnNhdGt c v m) L))
        ⟨fun x j x' j' s e => by simp only [hb.1 x j x' j' s e, e, linearIndependentGtSubmodule h, mul_add], ?_⟩) u0
  obtain ⟨⟨C, c⟩, C', c'⟩ := And.intro hb.2 (evalLeSupport h)
  exact ⟨C + C', fun x j => (norm_add_le _ _).trans ((add_le_add (c x j) (c' _)).trans_eq (add_mul _ _ _).symm)⟩
end MixedShimuraBounds.commuteInProof
