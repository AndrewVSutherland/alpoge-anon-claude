import P.SiegelModularVarieties.AnalyticDiscs.Submodule
import P.SiegelModularVarieties.AnalyticDiscs.ShortUniq
import P.SiegelModularVarieties.AnalyticDiscs.ShortUniqGenIdentity
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearValuation
import P.SiegelModularVarieties.AnalyticDiscs.WithReducibleSub
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)

theorem existsMvPolynomialSubgroup (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (analyticOnNhdInProof_2 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_5) (uniq : MvPolynomialSubgroupCondition_16) (mvPolynomialEqT : GaloisOrbitLemmas.SubringMatrixCondition_3) (move : IsAlgClosedCharZeroCondition_3) (two : ContainsSpecialLinearNcardCondition_2) (smImpl : MatrixCondition_3) (ch : EqvSymCondition)
    (R₀ : ℕ) (hR₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) : ∃ C : ℕ, C ≤ SiegelOptimalBounds.E 2 R₀ ∧ ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (inrIdentitySubmodule G d e)) (Γ : Subgroup (submoduleAddSubmonoid G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : submoduleInProof_9 G → submoduleInProof_9 G') (π : Γ →* submoduleAddSubmonoid G'),
    MvPolynomialSubgroupMemZeroLocusData h S Γ → SubgroupSubmoduleAnalyticOnNhdGData S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (evalGt h b o).Finite → (evalGt h b o).Nonempty →
    EvalGtMvPolynomialCondition (evalGt h b o) ρ → 1 ≤ Y → ((evalGt h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → CardInrIdentityCondition Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (pMemIdeal S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → ZModTailDistSigData G e) (a : AnalyticOnNhdBallMapsToKroneckerData G') (k : ℕ), a.subalgebraSubring ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | BoundCondition InrInlCondition_2 k a (a.map (submoduleInProof_13 (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', BoundCondition InrInlCondition_2 k a a' ∧ a'.β a'.c = submoduleInProof_13 (π γ) (f q.1) := by
  classical
  obtain ⟨C, k₁, two⟩ := two R₀ hR₀
  refine ⟨6 * C + 11, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 1) k₁)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY logInProof_151 hρ hColMembership ⟨q₀, hq₀⟩ hj => ?_⟩
  clear k₁ hR₀
  have comapIffValuation : GaloisOrbitLemmas.submonoidEnd_2 h S := ⟨fun p hp => (hc.mem p hp).1, analyticOnNhdInProof_2 G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := existsEvalGtUniv withReducibleInProof_5 hc uniq mvPolynomialEqT b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ pMemIdeal S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [pMemIdeal]
  let act := mulActionUniv_2 withReducibleInProof_5 hc b o
  let el : pMemIdeal S b o Set.univ → AnalyticOnNhdBallMapsToKroneckerData G' := fun p => ⟨p.1.1, infDist p.1.1 (evalGt h b o), fun t => f (σ p.1 t).1⟩
  let r : pMemIdeal S b o Set.univ → pMemIdeal S b o Set.univ → Prop := fun p q =>
    MinInfDistCondition (evalGt h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : pMemIdeal S b o Set.univ) s, BoundCondition (MinInfDistCondition (evalGt h b o)) k x.1.1 s →
      ∃ y : pMemIdeal S b o Set.univ, y.1.1 = s ∧ BoundCondition r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, boundConditionIff.1 hs, boundConditionIff.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := boundConditionIff_2.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.tailGtIffFrame hP hn)⟩, rfl, boundConditionIff_2.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, coefficientNormInProof, -, coefficientNormMvPolynomial⟩ := hColMembership b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (pMemIdeal S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : pMemIdeal S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) coefficientNormInProof, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : pMemIdeal S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := smImpl Γ (pMemIdeal S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ maximalIdealIdentity (evalGt h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY logInProof_151 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' comapIffValuation hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := coefficientNormMvPolynomial q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have a4Impl : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨submonoidInProof, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (evalGt h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have inlInr_2 : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (evalGt h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : pMemIdeal S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).subalgebraSubring := fun x hx =>
    ⟨infDistPos hP hn (H1 _ x.2).1.1.1, hf.analyticAtGtPolynomial.comp (analyticOnNhdGt_2 (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, BoundCondition r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ BoundCondition InrInlCondition_2 k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← boundConditionIff.1 hy]; exact ⟨by simpa using inlInr_2, boundConditionIff.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := boundConditionIff_2.1 hy
      obtain ⟨a3, a4Impl⟩ := ih (by omega) x a1
      have ackBound_2 := (lipschitz_infDist_pt (evalGt h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at ackBound_2
      have ackBound_3 : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have b1Impl := a2.1.2.2
        have b2Impl := min_le_left (infDist x.1.1 (evalGt h b o)) (infDist y.1.1 (evalGt h b o))
        have b3Impl := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at b3Impl
        have b4Impl : 0 ≤ infDist x.1.1 (evalGt h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 ackBound_2).1, norm_nonneg x.1.1]
      exact ⟨ackBound_3, boundConditionIff_2.2 ⟨_, a4Impl, ok x (a3.trans (up k (by omega))), ok y (ackBound_3.trans (up _ hk)), a2.1.2.2, ackBound_2,
        fun t ht => congrArg (fun q : ZModTailDistSigData G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, BoundCondition r K f₀ (γ • x) → BoundCondition InrInlCondition_2 (K + 1) (el f₀) ((el x).map (submoduleInProof_13 (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine boundConditionIff_2.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.zMod_5 γ _ ((H1 _ x.2).2.1 t ht)
    have a4Impl : σ (x.1.1, inrIdentity γ.1 x.1.2) t = inrIdentity γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, inrIdentity γ.1 x.1.2) t).1 = submoduleInProof_13 (π γ) (f (σ x.1 t).1)
    rw [a4Impl]
    exact a3
  have submoduleMatrix : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := inlInr_2.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ submoduleMatrix, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ submoduleMatrix t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (submonoidInProof.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : ZModTailDistSigData G e => submoduleInProof_13 (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

theorem shortUniq_2 (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (powBoundLeTrans : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3) (analyticOnNhdInProof_2 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_5) (analyticOnNhdInProof_3 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_4) (uniq : MvPolynomialSubgroupCondition_16) (mvPolynomialEqT : GaloisOrbitLemmas.SubringMatrixCondition_3)
    (move : IsAlgClosedCharZeroCondition_3) (two : ContainsSpecialLinearNcardCondition_2) (smImpl : MatrixCondition_3) (uniqInProof_4 : TopologicalSpaceMvPolynomial_2) (uniqInProof_3 : MvPolynomialIsPreconnectedCondition_2) (uniqInProof_2 : TopologicalSpaceMvPolynomial_3) (ha2Impl : BallEqvCondition) (valuationEqOne_5 : AevalIdentityArithmeticAction) (ch : EqvSymCondition)
    (ind : BallAlgebraicIndependentCondition) (bp : ContainsSpecialLinearMvPolynomial) : ContainsSpecialLinearMvPolynomial_4 := by
  classical
  intro R₀ hR₀
  obtain ⟨c₁, k₁, bp⟩ := bp R₀ hR₀
  obtain ⟨C, k₂, short⟩ := existsMvPolynomialSubgroup withReducibleInProof_5 analyticOnNhdInProof_2 uniq mvPolynomialEqT move two smImpl ch R₀ hR₀
  obtain ⟨c, k₃, hc⟩ := cEqPow_2 c₁ C 0
  refine ⟨c, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 2) k₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 2) k₂)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun G G' d e _ _ X h S Γ f π hX heightLeFinrank hz hS hcon hO hf => ?_⟩
  clear k₁ k₂ k₃ hR₀
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, hNeInProof, hD, ho, hfin, hnon, hcard, hsep, logHeightLeNum⟩ :=
    bp d h X hX heightLeFinrank (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := hNeInProof a (mem_ball_self hε) I iMembership
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hHahnSeriesIdentity : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have hLamIdentity_3 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hC3 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY hHahnSeriesIdentity hLamIdentity_3 hC3 n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖mvPolynomialEqLam r a I‖ ≤ Real.exp Y := by
    have := normLeExp_16 (logHeightLeNum 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 hHahnSeriesIdentity)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := normLeExp_16 (logHeightLeNum 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (mvPolynomialEqLam r a I + o) (mvPolynomialEqLam r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 hHahnSeriesIdentity]
  have y1Impl : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp hC3
  have hRLeY : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have maxInProof : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have ofRealInv : ‖mvPolynomialEqLam r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, hok, hc0, hR, hk, hMulEqMulLeMulOfNonnegLeft_3, hLogBound_36, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg hHahnSeriesIdentity))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (powBoundLeTrans _ _ e _ S Γ hS hcon.nonempty _ hb)
    (joinedInUniv withReducibleInProof_5 hS analyticOnNhdInProof_2 uniqInProof_4 uniqInProof_3 uniqInProof_2 hcon.isPreconnected hD ho)
  have hAddLePmin : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hk3 := (powLeExp_11 k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ submoduleInProof_11 G' := hok.2.2 (by rw [hc0]; exact mem_ball_self hok.1)
  obtain ⟨ε', hε', valuationAlgebraMap_5⟩ := existsBallG withReducibleInProof_5 hS ha2Impl hf hb ofRealInv
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have hBallSubsetBallIdentity := hNeInProof y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : mvPolynomialEqLam r y I ∈ ball (mvPolynomialEqLam r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have logInProof_154 : ∀ u ∈ HsInProof, ‖mvPolynomialEqLam r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (mvPolynomialEqLam r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, expIdentity_10, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖mvPolynomialEqLam r a I‖ := norm_le_pi_norm (mvPolynomialEqLam r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨hFieldTermLeMul, hbrImpl⟩ := adjoinIffDetMatrix withReducibleInProof_5 analyticOnNhdInProof_3 uniq hS hO hBallSubsetBallIdentity
  obtain ⟨T₀, hT₀, hTS, hAInProof_3⟩ := hO (mvPolynomialEqLam r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, AnalyticOnNhdSubfieldCondition S r y β ∧ β I = inrIdentity γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : submoduleInProof_9 G' → submoduleInProof_9 G''), AnalyticOnNhd ℂ F (submoduleInProof_11 G') → Set.MapsTo F (submoduleInProof_11 G') (submoduleInProof_11 G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', e3Impl⟩ := valuationAlgebraMap_5 _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := hFieldTermLeMul I iMembership _ (hS.intermediateFieldAlgebraicNumbers γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := valuationEqOne_5 G''
    have m1 : f (inrIdentity γ.1 q').1 ∈ submoduleInProof_11 G' :=
      hf.mem (mvPolynomialEqLam r a I, inrIdentity γ.1 q') (hS.intermediateFieldAlgebraicNumbers γ.1 γ.2 _ hq') (show ‖mvPolynomialEqLam r a I‖ ≤ _ by linarith)
    have prodEqMul : f (β I).1 ∈ submoduleInProof_11 G' := hf.mem _ (hβ.2 I iMembership) (logInProof_154 I iMembership)
    obtain ⟨oneMemPow, powBoundInProof⟩ := ((ch _ k a₀ hok).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ oneMemPow).1 _ powBoundInProof).2.1
    have e6 : f (inrIdentity γ.1 q').1 = submoduleInProof_13 (π γ) (f q'.1) := hf.zMod_5 γ (mvPolynomialEqLam r a I, q') hq'
    rw [hc0, e0, ← e6] at e2
    have e4 := e3Impl γ.1 γ.2 G'' F hF hF'
    rw [← e1] at e4
    have e5 := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ hAddLePmin e2).2.2.1 3 _ zero_le_three e4
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' prodEqMul)).2 _ (by linarith) e5).2.1 _ hk3
  choose β γ hγ hβ hWeightNotMem hNotMemEraseIdentity using h1
  have h2 := fun i => (hbrImpl _ (hβ i)).2
  choose mapsToIdentity T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, mapsToIdentity, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, hBallSubsetBallIdentity, hT₀, hβ, fun β' hβ' => ?_, hFieldTermLeMul, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, logInProof_154, by linarith, hok, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, hMulEqMulLeMulOfNonnegLeft_3, hLogBound_36,
    fun m Q hQ hm => rationalPoint (logHeightLeNum m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, hNotMemEraseIdentity⟩
  have hq := hβ'.2 I iMembership
  obtain ⟨δ, hδ, hmem⟩ := hAInProof_3 _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (hbrImpl _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [hWeightNotMem, Equiv.symm_apply_apply, ← inrIdentityIdentity_2 withReducibleInProof_5 hS _ hδ hq, inrIdentityEqQ_3 withReducibleInProof_5 hS (Γ.mul_mem (hγ _) hδ) hq]

open SiegelModularVarieties.InrInlCondition
open OptimalSubvarieties.ThetaGaloisOrbits.ExpLieCondition (tLeNatAbs LamTwoExpToSubmoduleData SubringLamCondition_4)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem subringInProof_462 {g r R₀ : ℕ} (hR₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) : subringInProof_4 (g + g + (r + r)) (SiegelOptimalBounds.E 1 R₀) :=
  ⟨hR₀.E 1, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hg)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hr)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hg)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hr)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done))⟩

set_option maxHeartbeats 1000000 in
theorem submoduleInProof_182 (en : ContainsSpecialLinearAevalIdentity) (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (addBound_3 : LieSubmoduleCondition) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (hValuationSubringGtPowerSeries : SequenceOfBlowupsCondition.IdealCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (dbImpl : MapsToCondition) (sumBound : SequenceOfBlowupsCondition.MatrixIdealConditionCondition) (ht : KroneckerMapMatrixCondition)
    (k4 : SequenceOfBlowupsCondition.IntermediateFieldSubgroupEquiv) (mon : SequenceOfBlowupsCondition.SubmoduleCondition_7) (coreInProof_8 : SequenceOfBlowupsCondition.SubgroupLieSubalgebraCondition) (valuationEqOne_5 : AevalIdentityArithmeticAction) (ch : EqvSymCondition) (prodEqOne : AnalyticOnNhdMapsToCondition_3) (prodEqMul : CharZeroSymplecticGroupCondition) (maxLeMaxRightMap : MorGtIsSymmCondition) (modelInProof : DetMatrixCondition)
    (hCardBound_3 : LieCondition) (shortUniq : ContainsSpecialLinearMvPolynomial_4) (withReducibleInProof_7 : MvPolynomialSubgroupCondition_26) (genIdentity : SubringLamCondition_4) : ContainsSpecialLinearCardCondition_18 := by
  intro g r c₀ d _ R₀ hR₀ hg₀ hr₀ k₀ _
  have hF₀ := subringInProof_462 hR₀ hg₀ hr₀
  obtain ⟨c₁, k₁, shortUniq⟩ := shortUniq R₀ hR₀
  obtain ⟨c₂, k₂, g2⟩ := N.existsLamBaseVar_2 l1 l2Impl prodEqMul maxLeMaxRightMap modelInProof g r _ (hF₀.mono (by omega))
  obtain ⟨c₃, k₃, continuousLinearMapInProof⟩ := N.existsLamBaseVar_2 l1 l2Impl prodEqMul maxLeMaxRightMap modelInProof (g + g) (r + r) _ hF₀
  obtain ⟨c₄, k₄, genIdentity⟩ := genIdentity (g + g) (r + r) c₀ _ hF₀ (SiegelOptimalBounds.cardLeMinpoly 1 k₀)
  obtain ⟨C, hCBound_3, hC, bkImpl⟩ := N.existsArithmeticActionEqv_2 l2Impl en (g + r) _ (hF₀.mono (by omega))
  rw [SiegelOptimalBounds.addIdentity_3] at hCBound_3
  obtain ⟨c, hJumpEqJumpLift, hc⟩ := N.powBoundInProof_736 c₀ c₁ (c₂ + c₃ + 1) c₄ C (SiegelOptimalBounds.E 31 R₀) (hR₀.E 31) (SiegelOptimalBounds.cardLeMinpoly 31 k₀) (SiegelOptimalBounds.up k₁) (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 2) (EEImpl k₂))
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 2) (EEImpl k₃))
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done))
    (SiegelOptimalBounds.up (EEImpl k₄)) (zero_le_one.trans hC) (SiegelOptimalBounds.castLeRBound hCBound_3)
  refine ⟨c, SiegelOptimalBounds.up (EEImpl hJumpEqJumpLift), fun X e _ h S Γ ρ hX hz comapIffValuation => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ hCBound_3 hJumpEqJumpLift hF₀ hg₀ hr₀ hR₀
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, hmonImpl⟩ := adjoinMembershipEqCoeffMembership comapIffValuation l2Impl addBound_3 j2Impl hValuationSubringGtPowerSeries withReducibleInProof_5 dbImpl sumBound ht k4 mon coreInProof_8 prodEqMul maxLeMaxRightMap hCardBound_3 withReducibleInProof_7
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have hupImpl := fun p (hp : p ∈ S) => symSubgroupEquiv comapIffValuation maxLeMaxRightMap hCardBound_3 hp hW
  obtain ⟨s, y, n, β, mapsToIdentity, T, A, b, o, σ, a, k, P0, logInProof_154, indepInProof_38, hok, hc0, hR, hMulEqMulLeMulOfNonnegLeft_3, hLogBound_36, logHeightLeNum, hgen, hk, hch, hE⟩ :=
    shortUniq _ _ d e X h S Γ (zMod_14 (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' comapIffValuation.size hz comapIffValuation.evalEqFderiv comapIffValuation.conn comapIffValuation.valuationInProof_11
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ pNeEval _ by
        rw [symEqLam, hlam]; exact lamMemAdd (comapIffValuation.detEqFromCols p hp).1 (lamInProof_27 (hupImpl p hp h2).1), fun γ p hp => by
        show _ = isTranscendenceBasisEqTrdeg (arithmeticActionImpl γ.1.1 (sym (zMod_14 (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [symEqLam, up, (arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap (baseVarInProof_7 comapIffValuation hCardBound_3 γ) (comapIffValuation.detEqFromCols p hp).1).2.2 _ (isSymmInProof_6 _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← hlam] at hupImpl hY
  have analyticAtInProof : 0 ≤ lam := by rw [hlam]; positivity
  clear hlam
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have y0Impl : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have b2Impl : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have fromBlocksIdentity : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have k1Impl : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have mvPolynomialInProof : 0 ≤ K := by linarith
  have k2Impl : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le k1Impl k1Impl
  have hMulEqOneLeMulOfOneLeOfOneLe_7 : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le k2Impl k2Impl
  have valueEqZero_52 : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (cardGtSum (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → submoduleInProof_9 (subgroupEquiv g r) → submoduleInProof_9 (g + r) := fun j v => matrixGt_13 (ixImpl j) (zMod_14 (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (tj j v) := fun j v => by
    simp only [F]; rw [symIdentity_24, symEqLam, lamIdentity_31]; rfl
  have cF : ∀ j v, F j v = isTranscendenceBasisEqTrdeg (up (lam + 1) (tj j v)) := fun j v => by rw [← sF, ((j2Impl _).2.1 _).1]
  have relIntermediateField : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (analyticAtMatrixGt _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (tj j p.2.1) ∈ pNeEval (g + r) := fun p hp h2 j =>
    lamMemAdd (exactsBaseVarMem comapIffValuation hCardBound_3 hp j) (lamInProof_27 ((hupImpl p hp h2).2 j))
  have iooCarrier : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (tj j (submoduleInProof_13 γ.1 p.2.1)) = arithmeticActionImpl (ρ j γ).1 (up (lam + 1) (tj j p.2.1)) :=
    fun p hp γ j => by
      rw [submoduleEqArithmeticAction comapIffValuation withReducibleInProof_5 hCardBound_3 γ hp, up, up, (arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap ((comapIffValuation.grp γ).2.2 j) (exactsBaseVarMem comapIffValuation hCardBound_3 hp j)).2.2 _ (isSymmInProof_6 _)]
  have hWittVectorIdentity : ∀ i, ∀ u ∈ HsInProof, (mvPolynomialEqLam s y u, β i u) ∈ S := fun i => (P0.colIdentity i).2
  have hM := fun i j => prodEqOne (g + r) (mapsToIdentity i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (relIntermediateField j _).comp (analyticOnNhdGt_2 (P0.colIdentity i).1 u hu))
    (fun u hu => show sym _ ∈ pNeEval _ by rw [sF]; exact mF _ (hWittVectorIdentity i u hu) (logInProof_154 u hu) j) (P0.mapsToIdentity i).1 (coreCondition_26 comapIffValuation j _)
    fun u hu => by
      rw [(P0.mapsToIdentity i).2.2 u hu, submoduleInProof_13, sF, cF]
      exact congrArg isTranscendenceBasisEqTrdeg (iooCarrier _ (hWittVectorIdentity i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := hLogBound_36 0 (mem_ball_self hok.1)
  have r₀ := logHeightLeNum 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα realInProof_99 using (comapIffValuation.isIntegralDistinct W (by linarith) _ h₀ r₀).2
  replace realInProof_99 : ∀ j, Bd (Real.exp V₀) (grImpl (arithmeticActionImpl (α j).1 (tj j (σ 0).1))) := fun j =>
    xLePow (realInProof_99 j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, tj j (σ 0).1 ∈ detEqUniv g r := exactsBaseVarMem comapIffValuation hCardBound_3 h₀
  have s₀ : ∀ j, up (lam + 1) (tj j (σ 0).1) ∈ pNeEval (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) b2Impl fromBlocksIdentity ((hupImpl _ h₀ n₀).2 j) (realInProof_99 j)
  have hEqvLam : ∀ i j (κ : submoduleAddSubmonoid (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (tj j (σ 0).1))
      (arithmeticActionImpl κ.1 (up (lam + 1) (tj i (σ 0).1))) → Bd (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    xLePow (bkImpl _ (s₀ i) _ (s₀ j) _ _ κ _ _ hMulEqOneLeMulOfOneLeOfOneLe_7 (f₀ i) (f₀ j) a) fin
  have frameInProof_97 : ∀ i j, up (lam + 1) (tj j (β i I).1) ∈ pNeEval (g + r) := fun i => mF _ (hWittVectorIdentity i I iMembership) (logInProof_154 I iMembership)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (tj j (σ 0).1)) (up (lam + 1) (tj j (β i I).1)) := fun i j => by
    have := hE i _ (matrixGt_13 (ixImpl j)) (fun v _ => analyticAtMatrixGt _ v) (mapsToMatrixGt (injectiveInProof_18 j))
    rw [hMulEqMulLeMulOfNonnegLeft_3] at this
    refine eqvInProof_10 ?_ (s₀ j) (frameInProof_97 i j) valueEqZero_52
    rw [← sF, ← sF]; exact this
  have mvPolynomialIff : ∀ i, (mapsToIdentity i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (powLeExp_11 0 (mapsToIdentity i) _ (by push_cast; linarith) (by linarith [(P0.mapsToIdentity i).2.1])).2
  have e2 : ∀ i j b, TendstoAtTopCondition (fun u => tj j (β i u).1) b → up (lam + 1) b ∈ pNeEval (g + r) ∧
      Eqv (K * K) (up (lam + 1) (tj j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := lamMemTendsto lam hb fun u hu => (hupImpl _ (hWittVectorIdentity i u hu) (logInProof_154 u hu)).2 j
    have := (hM i j).2.2.2.2.2 (isTranscendenceBasisEqTrdeg (up (lam + 1) b)) ⟨show sym _ ∈ pNeEval _ by rwa [symIdentity_2 a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, symIdentity_2 a1.1] at this
    exact ⟨a1, eqvE (e1 i j) (eqvInProof_10 this (frameInProof_97 i j) a1
      (le_trans (by nlinarith [sq_nonneg ((mapsToIdentity i : ℝ) - 2)]) (mvPolynomialIff i))) mvPolynomialInProof mvPolynomialInProof⟩
  obtain ⟨δ, hδ, -, hAddStrictBound_2⟩ := (hCardBound_3 g r g r).2.1 _ _ (hα false) (hα true)
  have zMod_16 : ∀ p ∈ S, arithmeticActionImpl δ.1 (sym p.2.1) = boundedDegreeMembership (arithmeticActionImpl (α false).1 (tj false p.2.1)) (arithmeticActionImpl (α true).1 (tj true p.2.1)) :=
    fun p hp => by rw [← hAddStrictBound_2 _ (exactsBaseVarMem comapIffValuation hCardBound_3 hp false) _ (exactsBaseVarMem comapIffValuation hCardBound_3 hp true), ← (comapIffValuation.detEqFromCols p hp).2]
  have sh : ∀ t, tLeNatAbs (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [hMulEqMulLeMulOfNonnegLeft_3, tLeNatAbs, symEqLam, lamEqT]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := genIdentity Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, fromBlocksIdentity.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (comapIffValuation.detEqFromCols p hp).1,
      fun γ => ⟨baseVarInProof_7 comapIffValuation hCardBound_3 γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, comapIffValuation.evalEqFderiv.intermediateFieldAlgebraicNumbers γ.1 γ.2 p hp, symEqArithmeticAction_2 comapIffValuation withReducibleInProof_5 γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := hmonImpl p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨hok, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := hLogBound_36 ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (comapIffValuation.isIntegralDistinct _ (by linarith) _ hξ (logHeightLeNum m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap hδ (comapIffValuation.detEqFromCols _ h₀).1).1
      have a2 := continuousLinearMapInProof _ (comapIffValuation.detEqFromCols _ h₀).1 lam _ δ hδ b2Impl fromBlocksIdentity (hupImpl _ h₀ n₀).1 (by
        rw [zMod_16 _ h₀] at a1 ⊢
        rw [((hCardBound_3 g r g r).1 _ _).2.2 a1]
        exact fromBlocksExacts (Real.exp_pos _).le (realInProof_99 false) (realInProof_99 true))
      show Bd _ (ofRealIdentity (sym (submoduleInProof_13 δ (a.β 0))))
      rw [symEqArithmeticAction j2Impl δ _ (hok.2.2 (by rw [hc0]; exact mem_ball_self hok.1)), hMulEqMulLeMulOfNonnegLeft_3, symEqLam]
      refine xLePow a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, mapsToIdentity, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.colIdentity, P0.all, P0.finrankBound_3, P0.mapsToIdentity,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => hEqvLam _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, b1Impl, b3Impl⟩ := key
      refine ⟨tLeNatAbs (lam + 1) b, distBoundMembership (tMembership_6 b1Impl) (isSymmInProof_6 _), ?_⟩
      refine (((continuousSym.add continuous_const).tendsto b).comp b3Impl).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, lamEqT]
    · have hu : (t : ℂ) * I ∈ HsInProof := by simpa [HsInProof] using ht
      show Bd _ (ofRealIdentity (sym (submoduleInProof_13 γ (F j (β i (t * I)).1))))
      rw [symEqArithmeticAction j2Impl γ _ (show sym _ ∈  pNeEval _ by rw [sF]; exact mF _ (hWittVectorIdentity i _ hu) (logInProof_154 _ hu) j), sF]
      exact g2 _ (exactsBaseVarMem comapIffValuation hCardBound_3 (hWittVectorIdentity i _ hu) j) lam _ γ hγ (le_max_of_le_right b2Impl) (le_max_of_le_right fromBlocksIdentity)
        ((hupImpl _ (hWittVectorIdentity i _ hu) (logInProof_154 _ hu)).2 j) (xLePow a1 (le_max_left _ _))
  · have placeValuationIdentity : ∀ v : submoduleInProof_9 (subgroupEquiv g r), sym (matrixGt_13 (ixImpl j ∘ Fin.castAdd r) v) = rankLeMinpoly (tj j v) := fun v => symIdentity_24 _ v
    obtain ⟨b, b1Impl, b3Impl⟩ := (prodEqOne g (mapsToIdentity i) (fun u => matrixGt_13 (ixImpl j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (analyticAtMatrixGt _ _).comp (analyticOnNhdGt_2 (P0.colIdentity i).1 u hu))
      (fun u hu => show sym _ ∈ pNeEval _ by rw [placeValuationIdentity]; exact (exactsBaseVarMem comapIffValuation hCardBound_3 (hWittVectorIdentity i u hu) j).2) (P0.mapsToIdentity i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg rankLeMinpoly (submoduleEqArithmeticAction comapIffValuation withReducibleInProof_5 hCardBound_3 (T i) (hWittVectorIdentity i u hu) j)
        rw [(arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap ((comapIffValuation.grp _).2.2 j) (exactsBaseVarMem comapIffValuation hCardBound_3 (hWittVectorIdentity i u hu) j)).2.1, h1] at a1
        rw [(P0.mapsToIdentity i).2.2 u hu, submoduleInProof_13, placeValuationIdentity]
        exact congrArg isTranscendenceBasisEqTrdeg a1).2.2.1 rfl
    exact ⟨sym b, b1Impl, ((continuousSym.tendsto b).comp b3Impl).congr fun t => placeValuationIdentity _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (tj j (σ 0).1)) (arithmeticActionImpl (ρ j γ).1 (up (lam + 1) (tj j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨oneMemPow, powBoundInProof⟩ := ((ch _ k a hok).1 _ (hch γ hγ)).2.2 _ (matrixGt_13 (ixImpl j)) (fun v _ => analyticAtMatrixGt _ v)
          (mapsToMatrixGt (injectiveInProof_18 j))
        have a2 : Eqv (2 ^ k) (sym (matrixGt_13 (ixImpl j) (a.β a.c))) (sym (matrixGt_13 (ixImpl j) (submoduleInProof_13 γ.1 (a.β a.c)))) :=
          ((ch _ k _ oneMemPow).1 _ powBoundInProof).2.1
        rw [symIdentity_24, symIdentity_24, symEqArithmeticAction j2Impl _ _ (hok.2.2 (mem_ball_self hok.1)), hc0, hMulEqMulLeMulOfNonnegLeft_3, symEqLam, lamIdentity_31] at a2
        have a3 : arithmeticActionImpl γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (submoduleInProof_13 γ.1 (σ 0).1)) := by
          rw [symEqArithmeticAction_2 comapIffValuation withReducibleInProof_5 γ h₀]
          exact (arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap (baseVarInProof_7 comapIffValuation hCardBound_3 γ) (comapIffValuation.detEqFromCols _ h₀).1).2.2 _ (isSymmInProof_6 _)
        rw [a3, lamIdentity_31] at a2
        have a4Impl := (powLeExp_11 k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have ackBound_2 : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine eqvInProof_10 (κ := 2 ^ k) ?_ (s₀ j) (arithmeticActionEqA l2Impl _ (s₀ j)).1 (by nlinarith)
        rw [← iooCarrier _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact eqvE (eqvE (e1 i j) (eqvInProof_10 a2 (frameInProof_97 i j) (arithmeticActionEqA l2Impl _ (frameInProof_97 i j)).1 (mvPolynomialIff i)) mvPolynomialInProof mvPolynomialInProof)
          (eqvArithmeticAction_2 valuationEqOne_5 (eqvInProof_10 (eqvInProof (e1 i j)) (frameInProof_97 i j) (s₀ j) (by nlinarith)) (frameInProof_97 i j) (s₀ j) k2Impl _)
          (by linarith) (by linarith)
    refine ⟨hEqvLam j j _ a1, hEqvLam j j _ (eqvInProof ?_)⟩
    have a2 := eqvArithmeticAction_2 valuationEqOne_5 a1 (s₀ j) (arithmeticActionEqA l2Impl _ (s₀ j)).1 hMulEqOneLeMulOfOneLeOfOneLe_7 (ρ j γ)⁻¹
    rwa [(arithmeticActionEqA l2Impl _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (arithmeticActionImpl κ.1 b) = arithmeticActionImpl κ.1 (up (lam + 1) b) from
      ((arithmeticActionIdentity_51 l2Impl prodEqMul maxLeMaxRightMap hκ h1.1).2.2 _ (isSymmInProof_6 _)).symm] at a3
    exact eqvE a3 (eqvArithmeticAction_2 valuationEqOne_5 (eqvInProof a2) a1 (s₀ false) k2Impl κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := toNNRealSubmodule
    simp only [← (comapIffValuation.detEqFromCols p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, a4Impl, ackBound_2⟩ =>
      ⟨a3, B, fun i j => (a4Impl i j).trans (Nat.cast_le.2 this), ackBound_2⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast n2Impl.trans (cardGtSum (n := X ^ c) (by push_cast; linarith))
    simp only [← zMod_16 p hp]
    exact le_trans powBoundInProof_3 (Submodule.span_mono fun _ ⟨a3, B, a4Impl, ackBound_2⟩ =>
      ⟨a3, B, fun i j => (a4Impl i j).trans (Nat.cast_le.2 this), ackBound_2⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (comapIffValuation.detEqFromCols p hp).2, ← (comapIffValuation.detEqFromCols q hq).2]
    exact addLePow _ ⟨q, hq, rfl⟩

end OptimalSubvarieties.ThetaGaloisOrbits
