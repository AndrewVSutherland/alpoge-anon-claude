import P.SiegelModularVarieties.UniformOptimalBounds.HImageDisjoint
import P.SiegelModularVarieties.UniformOptimalBounds.FieldIdentity
import P.SiegelModularVarieties.UniformOptimalBounds.AckAckLeAck

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.U
open SiegelModularVarieties Matrix Complex MvPolynomial hAddIdentity_13
variable {g M : ℕ}

theorem rangeCast_6 (f : subgroupRingAut) {𝒯} {𝔉 : Pt g → Prop} {c : ℝ} {b δ ω : ℕ} {C : ℕ → ℕ → ℕ} (hl : MatrixZModCondition g M 𝒯) (hG : FromBlocksMetricCondition g M)
    (hA : MetricBallCondition_5 g M) (hb : 16 ≤ b) (hM : M ≤ b) (hm : M ^ (2 * g) ≤ b) (hred : ∀ τ ∈ pNeEval g, ∃ γ : submoduleAddSubmonoid g, 𝔉 (arithmeticActionImpl γ.1 τ))
    (monotoneInProof_94 : ∀ τ, 𝔉 τ → MatrixIsSymmHermiteHermiteData c τ) (hS : FlipConditionCondition g c b) (hX : SubMembershipUnivCondition g M b) (hC : UnivCastCondition g M 𝔉 C)
    (hω : (iteratedTower 3 b * (C (δ + 1) (16 * b * 1) + 1)) ^ 8 ≤ ω) : NcardUnivCondition_3 rangeCast g M δ ω := by
  intro V hV
  have hmodImpl := f.coeffX_7 g M 𝒯 hl
  have hspImpl := f.coeffX_12 g M 𝒯 hl hG
  have hCutEqMin : MvPolynomialEvalCondition_5 (pNeEval g) (spanBound M) (⊥ : Subfield ℂ) δ V := hV.imp fun 𝒢 h => ⟨fun P hP => ⟨(h.1 P hP).1, fun m => by
    obtain ⟨q, hq⟩ := (h.1 P hP).2 m
    exact hq ▸ SubfieldClass.ratCast_mem (⊥ : Subfield ℂ) q⟩, h.2⟩
  have hK : SubmoduleCondition_4.AlgebraicIndependentGeneralCondition 1 ⊥ := ⟨0, Fin.elim0, algebraicIndependent_empty_type, fun i => i.elim0, ⊥, inferInstance,
    IntermediateField.finrank_bot.le, (bot_le : (⊥ : Subfield ℂ) ≤ IntermediateField.toSubfield ⊥)⟩
  have hM0Impl := hl.1
  have hz : 0 < 2 * M ^ 2 := by positivity
  have hζ : mvPolynomialInProof_7 M ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := by exact_mod_cast hM0Impl.ne'
    rw [mvPolynomialInProof_7, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp
  have hX' : ∀ d, ∀ p ∈ pNeEval g, F.IntermediateFieldFiniteDimensional ⊥ d (spanBound M p) → ∃ N ≤ b * d ^ b, LieMvPolynomialCondition M (lieMvPolynomial M p) N := fun d p hp hd => by
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hX d p hp hd
    exact ⟨n, h4, (((f.coeffX_9 g _ 𝒯 hl).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩
  have hcard : Fintype.card (toLexInProof g M) = M ^ (2 * g) := by simp [two_mul]
  obtain ⟨u, u1, primrecGtUnpair, wittVector, u4, hNLeT_2, hSupportEqSumLeCardNsmul⟩ := submoduleTrace.isomRelIdentity hb hM hm
  have hb0Impl : 0 < b := by omega
  obtain ⟨d₀, n₀, a1, -, a3, a4Impl, ackBound_2⟩ := submoduleTrace.topEqLam (C := (adjoinLeSubmodule g M).index * C (δ + 1) (2 * (8 * 1 * b)) * b)
    (c := C (δ + 1) (16 * b * 1) + 1) hb0Impl one_pos one_pos hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * 1 * b) = 16 * b * 1 by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((indexBound f.submoduleMatrix_17 f.coeffX hl).trans u1) primrecGtUnpair) (Nat.le_succ _)) wittVector u4 hNLeT_2
  have hO := spanBoundIndex (δ := δ + 1) (n := 8 * 1 * b) f hl hA hred monotoneInProof_94 hS hb0Impl (by positivity) hC
  have hcnt := SubmoduleCondition_4.cardBound_38 f hmodImpl hspImpl hz hζ hK hCutEqMin hb0Impl hX' hO a3 a1 a4Impl
  rw [hcard] at hcnt
  rw [pow_one, pow_one, mul_one (_ * _ ^ 5)] at ackBound_2
  have ackBound_3 := (ackBound_2.trans (submoduleTrace.powBoundInProof_162 hSupportEqSumLeCardNsmul (Nat.succ_pos _))).trans hω
  have hfin : {W | NcardUnivCondition M V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := hcnt s fun W hW => h1 hW
    omega
  refine ⟨hfin, ?_, fun W hW j => ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact ((hcnt _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans ackBound_3
  · obtain ⟨P, p1, p2, p3Impl⟩ := (SubmoduleCondition_4.mvPolynomialNeCard f hmodImpl hspImpl hz hζ hK hCutEqMin hb0Impl hX' hO a3 hW rfl).1 j
    rw [hcard] at p2
    exact ⟨_, P, Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ (hcnt {W} fun W' h => Finset.mem_singleton.1 h ▸ hW)).trans ackBound_3),
      p1, ⟨p2.1, fun _ => trivial⟩, p3Impl⟩

theorem computableCondition (f : subgroupRingAut) {C : ℕ → ℕ} (hl : subringInProof g M) (h : ∀ δ, NcardUnivCondition_3 Set.univ g M δ (C δ)) : SubgroupClosedCondition_2 g M fun δ => C δ ^ 2 := by
  intro Γ hΓ V hV δ hCutEqMin
  classical
  obtain ⟨hl, hG⟩ := hl
  obtain ⟨hfin, hn, hd⟩ := h δ V hCutEqMin
  have hmodImpl := f.coeffX_7 g M _ hl
  obtain ⟨-, -, hidx, -, hclImpl, hinv, -, -⟩ := f.submoduleMatrix_17 g M _ hl
  have hq := fun W' => naturalInProof_48.isLeastEqDim (a := fun (γ : submoduleAddSubmonoid g) τ => arithmeticActionImpl γ.1 τ) (W' := W') (f.coeffX_13 g M _ hl Γ hΓ) f.submoduleMatrix_13
    (f.coeffX_2 _ _ _ _ _ hmodImpl).1
    (fun τ hτ => ⟨arithmeticActionEqLinearMap f.coeffX τ, fun γ _ => ⟨arithmeticActionMembership f.coeffX γ hτ, fun δ _ => arithmeticActionIdentity_12 f.coeffX δ γ hτ⟩⟩)
    (fun W hW => ⟨arithmeticActionIdentity_39 f.coeffX hidx hinv Γ hW, fun γ _ => hclImpl γ W hW⟩)
    (fun S hS γ _ => (f.coeffX_9 g M _ hl).2.1 S hS γ) (inrBoundIff f.coeffX hl hΓ)
    (f.subIff_5 _ _ _ _ _ _ _ _ _ hmodImpl (f.coeffX_12 g M _ hl hG)).1 hV
  have hsub : {W | ClosedConditionCondition (formsImpl Γ) Γ V W} ⊆ fixedFieldMemIcc Γ '' {W | NcardUnivCondition M V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, (((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans
    hn).trans (Nat.le_self_pow two_ne_zero _), fun W' hW' j => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset (Set (Pt g)), ∀ W, W ∈ s ↔ NcardUnivCondition M V W ∧ zilberPinkConjectureEqToL M W = dim (formsImpl Γ) W' :=
    ⟨hfin.toFinset.filter fun W => zilberPinkConjectureEqToL M W = dim (formsImpl Γ) W', fun W =>
      Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
  have hd' : ∀ W ∈ s, MvPolynomialEvalCondition_10 Set.univ M (dim (formsImpl Γ) W') (C δ) W := fun W hW => ((hs W).1 hW).2 ▸ hd W ((hs W).1 hW).1
  choose! e P p0 p1 p2 p3Impl using fun W hW => hd' W hW j
  choose! k k1Impl k2Impl using fun W hW => (p2 W hW).1
  refine ⟨_, ∏ W ∈ s, P W, le_rfl, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k k2Impl⟩, fun _ => trivial⟩,
    fun τ hτ => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun W hW => (k1Impl W hW).trans (Nat.cast_le.1 (p0 W hW))).trans
      ((Nat.mul_le_mul_right _ (le_trans ?_ hn)).trans_eq (sq _).symm)
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun W hW => ((hs W).1 hW).1) hfin
  · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
    rw [map_prod]
    exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (p3Impl W ((hs W).2 ⟨h1, h3⟩) τ h2)

theorem computableConditionGood (f : subgroupRingAut) (hq : ∀ g M, 0 < M → ∀ T, T ∈ univFilter_2 g M ↔ GaloisOrbitLemmas.CardSubalgebraCondition T) (good : SubMembershipValuationCondition) (powBoundInProof_36 : ContainsSpecialLinearCondition_5) (schemeSetting_2 : ValuationConditionSubmoduleCondition) (algebraMapIdentity_3 : DifferentiableOnBallCondition_2)
    (logLeFinrank : BinaryPolynomialTopCondition) (evalMemMul : ValuationConditionSubringCondition_2) (eqn : ValuationConditionSubringCondition) (ht : SubringValuationConditionCondition) (ofRealIdentity : ContainsSpecialLinearCondition_3) : SubringRangeCastCondition := by
  refine ⟨fun g M δ hM hd => ?_, fun g M C => computableCondition f⟩
  have valuationLtOne := good g M hM hd
  generalize hb : E 20 M = b at valuationLtOne
  have factorialBoundIdentity := valuationLtOne.factorialBound
  obtain ⟨e1, e2⟩ := evalMemMul g M b valuationLtOne
  have lv : GaloisOrbitLemmas.subringInProof g M := ⟨dvd_trans ⟨4, rfl⟩ valuationLtOne.dvd, ⟨_, valuationLtOne.maxIdentity, hq g M hM⟩, valuationLtOne.overSpec, _, e1⟩
  have h := ht g M _ lv ⟨valuationLtOne.mono (rBound 30 b), e1, (eqn g M b valuationLtOne lv).mono (up le_rfl)⟩
  rw [addIdentity_3] at h
  have c := ofRealIdentity g M _ (factorialBoundIdentity.E _) (cardLeMinpoly _ valuationLtOne.subalgebraBound_2) hM (cardLeMinpoly _ valuationLtOne.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [addIdentity_3] at c
  have lo := valuationLtOne.low.trans valuationLtOne.le.1
  have t := algebraMapIdentity_3 g M _ (cardLeMinpoly _ lo) (schemeSetting_2 g M b valuationLtOne)
  rw [addIdentity_3] at t
  have residueEqZero : (0 : ℝ) < N.polynomialIdentity g := by exact_mod_cast N.polynomialIdentityPos g
  have k : E 74 b ≤ zilberPinkHeightsIdentity M := by
    rw [← hb, addIdentity_3]
    exact (ackBound_12 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  refine ⟨⟨valuationLtOne.maxIdentity, valuationLtOne.overSpec⟩, (eqn g M b valuationLtOne lv).mono ((up le_rfl).trans k), rangeCast_6 f valuationLtOne.maxIdentity valuationLtOne.overSpec valuationLtOne.as
    (le_trans (by norm_num) (factorialBoundIdentity.E _)) (cardLeMinpoly _ valuationLtOne.le.1) (cardLeMinpoly _ valuationLtOne.le.2) valuationLtOne.red.1 valuationLtOne.red.2.1
    ((powBoundInProof_36 g _ b factorialBoundIdentity valuationLtOne.subalgebraBound_2 (one_div_pos.2 residueEqZero) (by rw [one_div, inv_inv]; exact_mod_cast valuationLtOne.red.2.2)).mono (castLeRBound le_rfl))
    c (logLeFinrank g M _ hM (cardLeMinpoly _ lo) t) ?_⟩
  unfold submoduleInProof
  generalize zilberPinkHeightsIdentity M = κ at k
  have x1 : E (3 + (40 + 30)) b ≤ δ + 1 + κ := (up le_rfl).trans (k.trans (Nat.le_add_left _ _))
  have x2Impl : E (1 + 2) b ≤ δ + 1 + κ := (up le_rfl).trans x1
  have powBoundInProof_2 : δ ≤ δ + 1 + κ := by omega
  have powBoundInProof_8 : 1 ≤ δ + 1 + κ := by omega
  exact subringIdentityLeLam _ ((factorialBoundIdentity.E _).mono x1) x1 x2Impl powBoundInProof_2 powBoundInProof_8

end SiegelOptimalBounds.U
