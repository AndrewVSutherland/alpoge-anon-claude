import P.MixedShimuraVarieties.MixedLieSubalgebras.BallMembership

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem monoDepGt_2 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (ju : SubringClosedCondition_3) (jt : SubmoduleInrInlCondition) : SubringClosedCondition := fun g =>
    PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (b.extInProof_13 g) (b.conjInProof_13 g)) (ju g)) (jt g))
    fun M M0 ⟨⟨⟨⟨c, 𝒯, hg⟩, ha⟩, ju⟩, jt⟩ r 𝔲 D g₁ r₁ V ε hV hε => by
  classical
  have submoduleInProof_8 := b.extInProof_2 g r M c 𝒯 hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨c₁, _, hg₁⟩ := (b.extInProof_13 g₁).choose_spec.2 _ (b.extInProof_13 g₁).choose_spec.1 dvd_rfl
  have c0 := lt_min hg.red.1 hg₁.red.1
  obtain ⟨Γ, hΓ⟩ := submoduleInProof_8.fin
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := b.conjInProof_11 g r M c 𝒯 hg 𝔲 D
  have := s0.fintype
  obtain ⟨N₀, auImpl⟩ := addIffSubmoduleSubmodule_2 G l D.symm g₁ r₁
  obtain ⟨B, hB⟩ : ∃ B, ∀ U (T : Pt (g₁ + g + (r₁ + r))), bMemV U T < B ∧ rNeDistBound U T < B := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  have hEvalDistinctEqPull : ∀ γ : Γ.filter baseVarInProof, baseVarInProof γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z hZImpl using fun (γ : Γ.filter baseVarInProof) (Z : 𝒮) => subgroupMembership_5 G l submoduleInProof_8 Z.1 (hEvalDistinctEqPull γ)
  choose C hC using fun x : (Γ.filter baseVarInProof × 𝒮) × Fin B × Fin B => ballMembership_8 G l k b M0 hg (ha r 𝔲 D)
    (closedIdentity G b hg D (hEvalDistinctEqPull x.1.1) hV).1 (Z x.1.1 x.1.2) g₁ r₁ c0 hε x.2.1 x.2.2
  refine ⟨(∑ x, C x) * (1 + N₀ : ℕ) ^ ε, fun s hs' n N S submoduleMatrix h1 h2 h3 => ?_⟩
  obtain ⟨γ₁, r1, r2⟩ := (l.extInProof_8 g₁ r₁).2.2.2.2.2.2 _ (fun τ h => (hg₁.red.2 τ h).imp fun _ => hcMulLeMulOfNonnegRight c0 (min_le_right _ _)) s hs'
  rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul] at h3
  obtain ⟨x, S', t1, t2, t3Impl⟩ := logPos_2 C (fun x p => ∃ q ∈ detEqUniv g r, IdealIndRenameBindData (D.θ p) (D.θ q) ∧ arithmeticActionImpl x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).idealMvPowerSeries ∧
      MorGtSubmoduleCondition (min c c₁) (arithmeticActionImpl x.1.1.1.1 q) ∧ arithmeticActionImpl x.1.1.1.1 q ∈ arithmeticActionImpl x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.zilberPinkConjectureEqToL (D.aevalIdentity_2 (arithmeticActionImpl x.1.1.1.1 q)) = n ∧ ∃ 𝔥, IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) (arithmeticActionImpl x.1.1.1.1 q)) ∧ TotalDegreeCondition 𝔥 ((1 + N₀) * N) ∧
        bMemV (integralBound 𝔥) (boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) (arithmeticActionImpl x.1.1.1.1 q)) = x.2.1 ∧ rNeDistBound (integralBound 𝔥) (boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) (arithmeticActionImpl x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ detEqUniv g r, IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) T) → T ∈ D.aevalIdentity_2 (arithmeticActionImpl x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, a4Impl, ackBound_2⟩ := h1 p hp
    have m := wSubsetX_2 hV a1
    obtain ⟨Y, b1Impl, b2Impl⟩ := s1 p m
    obtain ⟨b3Impl, -, -, _, -, b4Impl⟩ := s2 Y p b2Impl
    obtain ⟨-, n1, -, n2Impl⟩ := ((l.extInProof_3 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, q1Impl, q2Impl⟩ : ∃ q ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲) p, q ∈ Y.Z :=
      ⟨_, n2Impl.ge ⟨_, (b4Impl.self_of_nhdsWithin m).1, rfl⟩, (b4Impl.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := (l.extInProof_8 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => hcMulLeMulOfNonnegRight c0 (min_le_left _ _)) q q1Impl.1
    obtain ⟨γ', continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ := (hΓ γ g1).2
    have liftExistsNatGe := arithmeticActionMembership G l (baseVarInProof_2 l decayLog) q1Impl.1
    have impLieMem : arithmeticActionImpl γ'.1 (arithmeticActionImpl (γ'⁻¹ * γ).1 q) = arithmeticActionImpl γ.1 q := by
      rw [← arithmeticActionIdentity G l (baseVarInProof_2 l decayLog) subgroupInProof_2 q1Impl.1, mul_inv_cancel_left]
    have subDep_3 := (D.sep p m _ liftExistsNatGe).2 ⟨_, decayLog, q, q1Impl, rfl⟩
    have finrankPosTransLe := hZImpl ⟨γ', Finset.mem_filter.2 ⟨continuousLinearMapInProof, subgroupInProof_2⟩⟩ ⟨Y, b1Impl⟩ _ decayLog q ⟨b3Impl q1Impl, q2Impl⟩
    rw [mul_inv_cancel_left] at finrankPosTransLe
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.aevalIdentity_2 (arithmeticActionImpl γ.1 q) = arithmeticActionImpl γ.1 '' D.aevalIdentity_2 p := by
      rw [((jt r 𝔲 D V hV q q1Impl.1).2 γ g1).2.1, ((jt r 𝔲 D V hV p m).1 q q1Impl.1 ((D.sep p m q q1Impl.1).2 (xMembership _ q1Impl))).1]
    obtain ⟨minimalInProof_3, d1, d2⟩ := auImpl 𝔥 _ N a3 a4Impl
    obtain ⟨δ, d3, -, mulLePow⟩ := (l.lieCondition g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨hFrame_76, valuationIdentity_8⟩ := existsDerivation G δ minimalInProof_3
    have valueEqZero_18 := (d2 s hs' q q1Impl.1).2 ⟨p, ((l.extInProof_12 g r _ p n1).2.1 q q1Impl).2.1.ge (yMemSubmoduleSubmodule _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨continuousLinearMapInProof, subgroupInProof_2⟩⟩, ⟨Y, b1Impl⟩), ⟨_, (hB (integralBound hFrame_76) (boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) (arithmeticActionImpl γ.1 q))).1⟩,
      ⟨_, (hB (integralBound hFrame_76) (boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) (arithmeticActionImpl γ.1 q))).2⟩), _, liftExistsNatGe, subDep_3, ?_⟩
    rw [impLieMem, e1]
    refine ⟨finrankPosTransLe.1, g2, ⟨⟨_, ackMembershipMembership hV a1 liftExistsNatGe subDep_3, impLieMem⟩, finrankPosTransLe.2⟩, (closedIdentity G b hg D g1 cl).2.2.trans a2, hFrame_76,
      mulLePow s hs' q q1Impl.1 ▸ ((traceDivisibility G l d3 valuationIdentity_8).2.2 _ valueEqZero_18.1).2.1 valueEqZero_18, prodLeDegree ((traceDivisibility G l d3 valuationIdentity_8).1 _ d1) (by nlinarith), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := arithmeticActionMembership G l (baseVarInProof_3 l g1) hT
    have f2 := arithmeticActionIdentity_2 G l (baseVarInProof_3 l g1) hT
    rw [inv_inv] at f2
    have f3Impl := ((traceDivisibility G l (baseVarInProof_3 l d3) (derivationInProof_5 δ valuationIdentity_8)).2.2 _ h.1).2.1 h
    rw [← f2, ← mulLePow s hs' _ f1, arithmeticActionIdentity_2 G l d3 (((l.lieCondition g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at f3Impl
    obtain ⟨T', f4, f5⟩ := (d2 s hs' _ f1).1 f3Impl
    exact ⟨_, ackMembershipMembership cl (ackBound_2 T' f4.1 f5) f1 (invNeZeroSmulSmul ((D.sep _ f1 _ f4.1).2 (xMembership _ f4))), f2⟩) h3
  choose! q q1Impl q2Impl q3Impl q4Impl using t2
  obtain ⟨T, u1, primrecGtUnpair, wittVector, u4, hNLeT_2⟩ := hC x _ r2 n _ (S'.image fun p => arithmeticActionImpl x.1.1.1.1 (q p)) (Nat.mul_pos (by omega) submoduleMatrix)
    (Finset.forall_mem_image.2 q4Impl) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := q2Impl p hp
        obtain ⟨a', a2, a3⟩ := invNeZeroSmulSmul (q2Impl p' hp')
        rw [← arithmeticActionIdentity_2 G l (hEvalDistinctEqPull x.1.1) (q1Impl p' hp'), ← show _ = arithmeticActionImpl _ (q p') from e, arithmeticActionIdentity_2 G l (hEvalDistinctEqPull x.1.1) (q1Impl p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((jt r 𝔲 D V hV p (wSubsetX_2 hV (h1 p (t1 hp)).1)).1 _ (q1Impl p hp) (q2Impl p hp)).2 (((jt r 𝔲 D V hV _ (q1Impl p hp)).2
    _ (hEvalDistinctEqPull x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (closedIdentity G b hg D (hEvalDistinctEqPull x.1.1) hV).1 primrecGtUnpair (e ▸ q3Impl p hp) wittVector u4 hNLeT_2))⟩
end OptimalSubvarieties
