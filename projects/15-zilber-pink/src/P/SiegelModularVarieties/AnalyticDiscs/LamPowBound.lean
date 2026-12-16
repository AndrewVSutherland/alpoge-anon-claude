import P.SiegelModularVarieties.AnalyticDiscs.FromBlocksApplyFunSum
import P.MixedShimuraVarieties.MixedShimuraData.ToBlocksFromBlocksN
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd AnalyticOnNhdBallMapsToKroneckerData BoundCondition InrInlCondition_2 FamImpl SubGenBotBotMemCases Eqv mulAutConj)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open SiegelModularVarieties.GaloisOrbitLemmas.G

theorem coeffEqConstantCoeff (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (liftExistsNatGe : MumfordTateBounds.MvPolynomialTotalDegreeCondition_6) (t3Impl : GaloisOrbitLemmas.LieSpanInsertCondition) (baseSuppIdentity : GaloisOrbitLemmas.DifferentiableCondition) (gramCard : GaloisOrbitLemmas.FamSubmonoidCondition) : MvPolynomialAlgebraicNumbers := by
  intro g r
  obtain ⟨κ, hκ⟩ := liftExistsNatGe g 1 one_pos
  obtain ⟨C, hC, hT⟩ := t3Impl g
  obtain ⟨cF, hF⟩ := baseSuppIdentity g
  obtain ⟨c₂, h₂⟩ := gramCard g
  obtain ⟨e, he⟩ := powBoundInProof_26 C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), ?_⟩
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS hspImpl hq h0 hm hb hact valuationBound_4 hε hsmImpl
  have inlEqMvPolynomial : ∀ τ, SiegelModularVarieties.IntegralIdentityLogCondition 𝔥 τ → SiegelModularVarieties.SubSubmoduleCondition 𝔥 τ := fun τ h => ((dimInProof_5 g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (inlEqMvPolynomial _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (hspImpl hx)
  obtain ⟨v, hvImpl⟩ := ((addBound_3 g 𝔥 _ (inlEqMvPolynomial _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have b3Impl : Bd (B ^ (e + 1)) v := by
    refine xLePow ((hT 𝔥 _ N' v (inlEqMvPolynomial _ a0) hvImpl).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at hsmImpl
  generalize B ^ (e + 1) = X at x1 b3Impl hsmImpl
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, castAddCard_2⟩ := hF (GaloisOrbitLemmas.spanInsert v)
  have hw : ∀ T ∈ detEqUniv g r, SequenceOfBlowupsCondition.isTranscendenceBasisEqTrdeg (rankLeMinpoly T) ∈ submoduleInProof_11 g ∧ castAddNatAdd (SequenceOfBlowupsCondition.isTranscendenceBasisEqTrdeg (rankLeMinpoly T)) = ofRealIdentity (rankLeMinpoly T) := fun T hT => by
    have e1 := (j2Impl g).1 (rankLeMinpoly T) hT.2
    exact ⟨by change sym _ ∈ pNeEval g; rw [e1]; exact hT.2, congrArg ofRealIdentity e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨xLePow (hS γ hγ).1 x1, xLePow (hS γ hγ).2 x1⟩) b3Impl _ hm (xLePow hb.2.2.1 x1)
    (hT 𝔥 _ N' v (inlEqMvPolynomial _ a0) hvImpl).1 (le_trans (le_of_eq (by ring)) hsmImpl) fun γ ⟨L, w1Impl, w2Impl⟩ => by
      obtain ⟨b1Impl, b2Impl⟩ := valuationBound_4 γ ⟨L, w1Impl.trans (by nlinarith), w2Impl⟩
      rw [← hact, ← (hw _ b1Impl.1).2]
      refine ((castAddCard_2 _ (hw _ b1Impl.1).1).2 X _ hX (by rw [(hw _ b1Impl.1).2]; exact xLePow b1Impl.2.2.1 x1)).2 fun p q => ?_
      refine b2Impl (fun T => Φ (SequenceOfBlowupsCondition.isTranscendenceBasisEqTrdeg (rankLeMinpoly T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((castAddCard_2 _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact xLePow hT.2.2.1 x1)).1
          (iffCast.2 b3Impl) p q) fun T h => ?_
      rw [(castAddCard_2 _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (inlEqMvPolynomial _ (hq T h)) hvImpl).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (dimInProof_5 g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((logLeMul g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (inlEqMvPolynomial _ a0) hvImpl).2.2.2.1 _ (key τ hτ))⟩)

theorem ofRealIdentity_8 {G : ℕ} (γ : submoduleAddSubmonoid G) {𝔩 lieInProof_138 : Lie G} (h : SiegelModularVarieties.numberFieldHeight (derivationInProof γ.1) 𝔩 lieInProof_138) (hle : lieInProof_138 ≤ 𝔩) : lieInProof_138 = 𝔩 := by
  have e : ∀ A : matrixSymplecticGroup G ℚ, castMatrixMatrix ℚ γ A = derivationInProof γ.1 * A * (derivationInProof γ.1)⁻¹ := fun A => by rw [← mulEqOne_9]; rfl
  let φ : 𝔩.toSubmodule →ₗ[ℚ] 𝔩.toSubmodule :=
    { toFun := fun A => ⟨derivationInProof γ.1 * A.1 * (derivationInProof γ.1)⁻¹, hle ((h A.1).1 A.2)⟩
      map_add' := fun A B => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c A => Subtype.ext (by simp) }
  have hi : Function.Injective φ := fun A B hAB => Subtype.ext (by
    rw [← xIdentity_18 γ A.1, ← xIdentity_18 γ B.1, e A.1, e B.1]
    exact congrArg (fun x : 𝔩.toSubmodule => castMatrixMatrix ℚ γ⁻¹ x.1) hAB)
  refine le_antisymm hle fun A hA => ?_
  obtain ⟨B, hB⟩ := LinearMap.injective_iff_surjective.1 hi ⟨A, hA⟩
  have : derivationInProof γ.1 * B.1 * (derivationInProof γ.1)⁻¹ = A := congrArg Subtype.val hB
  exact this ▸ (h B.1).1 B.2

theorem lamPowBound (l2Impl : TendstoFilterCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) (subSubmodule : SubmoduleSubmoduleLieCondition_2) : submonoidSubgroupSubalgebra := by
  intro g r c₀ Γ _ ρ π 𝒯 A a lam Y D T hT h P hP
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := subSubmodule g r T (D.mem hT)
  have hb : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  have h1 : ∀ γ ∈ A, ∀ x ∈ closedBallMembership ⊥ T, castMatrixMatrix ℚ (ρ γ) x ∈ closedBallMembership ⊥ T := fun γ hγ x hx => by
    have a1 := (((sizeInProof g r).2.2 T (D.mem hT)).2.2.2.2.2 ⊥ hb).1
    have a2 := a1.submoduleSubmoduleIff.1 (n2Impl (n1.submoduleSubmoduleIff.2 (h γ hγ)))
    have a3 := (modelInProof_3 g r _ ((prodEqMul g r).2.2.1 _ (D.baseVarInProof_4 γ).1).1).2.2.1 ⊥ T (D.mem hT)
    rw [← (l2Impl (g + r)).1] at a3
    have a4Impl := ofRealIdentity_8 _ a3 (sup_le (((sizeInProof g r).2.2 _ a2.1).2.1 _ a2.2.2) le_sup_right)
    have ackBound_2 := (powBoundInProof_3 _ (D.baseVarInProof_4 γ).1 x).1 hx
    rw [closedBallMembership, a4Impl, ← mulEqOne_9] at ackBound_2
    exact ackBound_2
  have h2 : ∀ γ, ∀ x ∈ closedBallMembership ⊥ T, castMatrixMatrix ℚ (ρ γ) x ∈ closedBallMembership ⊥ T := fun γ => by
    have : γ ∈ Submonoid.closure A := D.gen ▸ Submonoid.mem_top γ
    induction this using Submonoid.closure_induction with
    | mem γ hγ => exact h1 γ hγ
    | one => intro x hx; rwa [map_one, xIdentity_13]
    | mul γ δ _ _ a b => intro x hx; rw [map_mul, mulIdentity_111]; exact a _ (b x hx)
  obtain ⟨p1, -, -, p2, -⟩ := (sizeInProof g r).2.2 P (D.mem hP)
  refine p1.up (fun x hx => toNNRealSubmodule x (p1.2.1 x hx) ((p2 _ n1.2.1).1 ⟨D.mem hP, n1.2.1, fun y hy => ?_⟩ hx)) n1.2.1
  have a1 : _ ∈ integralBound (closedBallMembership ⊥ T) := D.mon (closedBallMembership ⊥ T).toSubmodule (fun x hx => ⟨n1.2.1 x hx, fun γ => h2 γ x hx⟩) P hP T hT y hy
  have a2 := ((((sizeInProof g r).2.2 T (D.mem hT)).2.2.1 _ n1).1).2.2 y hy
  convert add_mem a1 a2 using 1
  noncomm_ring

end OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition
