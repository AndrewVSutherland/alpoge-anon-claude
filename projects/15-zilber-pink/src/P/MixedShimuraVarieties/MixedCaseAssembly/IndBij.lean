import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.MixedShimuraVarieties.MixedCaseAssembly.DerivInd
import P.MixedShimuraVarieties.MixedCaseAssembly.BIsHomogeneousX

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.arithmeticActionSubring
open Matrix Complex SymplecticEmbeddingZilberPink.B PureShimura.mvPolynomialInProof_2 Filter Topology Metric
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 toLexInProof submoduleAddSubmonoid SubringIsHomogeneousOneData pNeEval ofRealIdentity den spanBound polynomialMvPolynomial adjoinLeSubmodule IdealIndRenameBindData)
open SiegelModularVarieties.colIdentityMemValuationSubring (fractionRingAlgebraMap matrixIff coreCondition mulEqOne_16)
theorem spanBoundGt (a2 : SiegelModularVarieties.submoduleMatrix_4) (st : SiegelModularVarieties.SubgroupOverCondition) (lc : SiegelModularVarieties.IsCompactSpanBoundCondition) (j2Impl : SiegelModularVarieties.SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (matrixInProof_8 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSymCondition) (isHomogeneousIdentity : SymplecticEmbeddingZilberPink.MatrixIsHomogeneousCondition) (fr : SubringAddSubgroupCondition) (lv : F.CanonicalHeightsImpl) {g N D ρ π 𝒯}
    (s : InjectiveLinearMapCondition D ρ π) (maxLeMaxRightMap : 3 ∣ N) (lamIdentity : SiegelModularVarieties.MatrixZModCondition g N 𝒯) : ∃ (Λ : _) (k r : ℕ) (H : _ → ℂ) (t : _ → Pt g), (∀ τ ∈ pNeEval g, t (π τ) = τ) ∧
      (∀ y ∈ D.X, H y ≠ 0) ∧ SubgroupMemPtsMvPolynomialDerivData D N Λ k fun y (I : Fin r → toLexInProof g N) => H y * ∏ l, spanBound N (t y) (I l) := by
  classical
  obtain ⟨b, rfl, h⟩ := rangeInclusionIdentity s
  have l1 := SiegelModularVarieties.coefficientNormInProof_2
  have l2Impl := SiegelModularVarieties.zmultiplesInProof
  obtain ⟨s1, -, s2, n0, -⟩ := a2 g N 𝒯 lamIdentity
  obtain ⟨e, e0, -, s3Impl⟩ := st g N 𝒯 lamIdentity
  replace lc := lc g N 𝒯 lamIdentity
  obtain ⟨inlInr_2, -, _, c', _, -, -, -, -, -, B⟩ := lamIdentity
  obtain ⟨t, ht⟩ : ∃ t : MatrixMvPolynomialCondition D.n ℝ → Pt g, ∀ τ ∈ pNeEval g, t (π τ) = τ := ⟨_, h.bij.2.1.leftInvOn_invFunOn⟩
  have ind : ∀ {P : MatrixMvPolynomialCondition D.n ℝ → Prop}, (∀ τ ∈ pNeEval g, P (π τ)) → ∀ y ∈ D.X, P y := fun a y m =>
    let ⟨τ, u, q⟩ := h.bij.2.2 m; q ▸ a τ u
  obtain ⟨im, H, h1, p, q, p0, q0, h2⟩ := h.wt ht fr isHomogeneousIdentity
  obtain ⟨r, hr⟩ : ∃ r, r + 1 = 2 * e * q := ⟨_, Nat.succ_pred_eq_of_pos (by positivity)⟩
  obtain ⟨Φ, f1, f2⟩ : ∃ Φ : submoduleAddSubmonoid g →* memPts D.n, (∀ β, ArithmeticActionCondition_2 D.L D.y₀ (Φ β)) ∧ ∀ β, subgroupInProof b β.1 (Φ β).1 := by
    choose Φ f1 f2 using h.existsIsAlgebraic l2Impl
    exact ⟨.mk' Φ fun β δ => Units.ext ((f2 _).toPIdentity h.inj (mulEqOne_16 _) ((f2 β).mul (f2 δ))), f1, f2⟩
  have le : (adjoinLeSubmodule g N).map Φ ≤ D.subMembership N := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D N).1 _).2 ⟨f1 β, expSymIffCardIdentity.2 (((f2 β).polynomialIdentity N).toPIdentity (w' := fractionRingAlgebraMap N β⁻¹.1) (h.injectiveRangeInclusion_2 inlInr_2)
      (by rw [← map_mul, mulEqOne_16, map_one]) fun x => ?_)⟩
    rcases B.idealIdentity_2 β u with a | a <;> rw [matrixIff.1 (coreCondition (dvd_mul_left N 2) a)] <;> simp
  have nm : ∀ i, (fun y => spanBound N (t y) i) ∈ mvPolynomialInProof_2.minpolyIdentity D := fun i => h.minpolyIdentity ht fr isHomogeneousIdentity (f := fun τ => spanBound N τ i) (B.differentiableAtGtTop i)
    (SubdomainZilberPink.LieMvPolynomialCondition_3.normGt_4 j2Impl matrixInProof_8 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ pNeEval g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(adjoinLeSubmodule g N).map Φ, p * e, r + 1, fun y => H y ^ (p * e), t, ht, fun y m => (H0 y m).1,
    ⟨mul_pos p0 e0, inlInr_2, maxLeMaxRightMap, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (prodDistinct fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩
  · refine (Subgroup.finiteIndex_of_le (Subgroup.le_comap_map Φ (adjoinLeSubmodule g N))).index_ne_zero ?_
    rw [Subgroup.index_comap]
    refine Subgroup.relIndex_eq_zero_of_le_right (fun γ u => ?_) z
    obtain ⟨β, a⟩ := h.xIdentity_6 l2Impl l1 (subgroupEquiv_2 lv u)
    exact ⟨β, Units.ext ((f2 β).toPIdentity h.inj (mulEqOne_16 _) a)⟩
  · rintro _ ⟨β, u, rfl⟩
    refine ind fun τ m => ?_
    obtain ⟨z, -, a⟩ := (s1 β).1 u τ m
    obtain ⟨c, c1, -⟩ := valuationBound (n0 τ m)
    have w := (s3Impl 1 _ (MvPolynomial.isHomogeneous_X ℂ c)).inv β u τ m
    simp only [MvPolynomial.eval_X, a, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at w
    beta_reduce
    rw [← h.arithmeticActionImpl l2Impl (f2 β) m, ht τ m, ht _ (SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionMembership l2Impl β m), a]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const]
    rw [show z ^ (r + 1) = ((den β.1 τ).det ^ q) ^ e by
      rw [hr, pow_mul, mul_right_cancel₀ (pow_ne_zero _ c1) w, pow_right_comm], pow_mul, ← mul_assoc, ← mul_pow, (h2 τ m).2 β _ (f2 β)]
    ring
  · obtain ⟨c, c1, -⟩ := valuationBound (n0 τ m)
    have a' : ∀ i, spanBound N τ' i * (H (π τ') ^ (p * e) * spanBound N τ' c ^ r) = spanBound N τ i * (z * (H (π τ) ^ (p * e) * spanBound N τ c ^ r)) :=
      fun i => by
        have := congrFun a (Fin.cons i fun _ => c)
        simp only [Pi.smul_apply, smul_eq_mul, comapIffValuation, ht τ m, ht τ' m'] at this
        rw [this, mul_left_comm]
    have g0Impl := mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (p * e) (h2 τ m).1) (pow_ne_zero r c1))
    obtain ⟨β, u, rfl⟩ := B.sep τ m τ' m' (evalIffAeval g0Impl (right_ne_zero_of_mul ((a' c).trans_ne (mul_ne_zero c1 g0Impl))) a')
    exact ⟨_, le ⟨β, u, rfl⟩, _, rfl, h.arithmeticActionImpl l2Impl (f2 β) m⟩
  · have o := H0 _ (a.2.1 0 (mem_ball_self one_pos))
    obtain ⟨c, c1, -⟩ := valuationBound (n0 _ o.2)
    exact im y a (hasDerivAtInProof_3 B (x := fun r => t (y r)) (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j =>
      differentiableAtGt_2 a (h.existsNeZeroInjective ht fr isHomogeneousIdentity i j).1) (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (H0 _ (a.2.1 r u)).2)
      (isHomogeneousEqEval (f := fun r => spanBound N (t (y r))) (fun x => H (y x) ^ (p * e) * spanBound N (t (y x)) c ^ r) (fun i => differentiableAtGt_2 a (nm i).1)
        (((differentiableAtGt_2 a h1.1).pow _).mul ((differentiableAtGt_2 a (nm c).1).pow r)) (mul_ne_zero o.1 (pow_ne_zero r c1))
        fun i => by simpa only [comapIffValuation] using w (Fin.cons i fun _ => c)))
  · obtain ⟨S, u, a⟩ := B.aevalIdentity_3 τ m
    have ev : ∀ y, MvPolynomial.eval (fun I : Fin (r + 1) → toLexInProof g N => H y ^ (p * e) * ∏ l, spanBound N (t y) (I l))
        (∏ i ∈ S, MvPolynomial.X fun _ => i) = (H y ^ (p * e)) ^ 4 ^ g * SiegelModularVarieties.aevalIdentity_3 N S (t y) ^ (r + 1) := fun y => by
      simp only [map_prod, MvPolynomial.eval_X, Fin.prod_const]
      rw [Finset.prod_mul_distrib, Finset.prod_const, B.card S u, Finset.prod_pow, SiegelModularVarieties.aevalIdentity_3]
    obtain ⟨l, hl⟩ := (rangeInclusion ℝ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.injectiveRangeInclusion)
    have pc : ContinuousOn π (pNeEval g) := ((l.continuous_of_finiteDimensional.comp_continuousOn (l1 g).2.2.1).const_smul
      (2 : ℝ)⁻¹).congr fun x v => by
        change _ = (2 : ℝ)⁻¹ • l (ofRealIdentity x)
        rw [h.ofRealIdentity x v, map_smul, inv_smul_smul₀ two_ne_zero]
        exact (LinearMap.congr_fun hl _).symm
    refine ⟨4 ^ g, ∏ i ∈ S, MvPolynomial.X fun _ => i, by positivity, ?_, (ev _).trans_ne (mul_ne_zero
      (pow_ne_zero _ (pow_ne_zero _ (h2 τ m).1)) (pow_ne_zero _ (by rw [ht τ m]; exact a))), fun ε ε0 => ?_⟩
    · rw [← B.card S u, Finset.card_eq_sum_ones]
      exact .prod _ _ _ fun i _ => MvPolynomial.isHomogeneous_X _ _
    obtain ⟨K, k1Impl, k2Impl, k3⟩ := lc _ (lt_min ε0 one_pos)
    refine ⟨π '' K, Set.forall_mem_image.2 fun x v => h.bij.1 (k1Impl v), k2Impl.image_of_continuousOn (pc.mono k1Impl), ind fun x v w _ => ?_⟩
    obtain ⟨β, o, x', v', rfl⟩ := k3 S u x v (rtImpl r.succ_ne_zero ε0 (by positivity) (norm_nonneg _) (by
      obtain ⟨c, -, c1⟩ := valuationBound (n0 x v)
      have := norm_le_pi_norm (fun I : Fin (r + 1) → toLexInProof g N => H (π x) ^ (p * e) * ∏ l, spanBound N x (I l)) fun _ => c
      rw [Fin.prod_const, norm_mul, norm_pow (spanBound N x c)] at this
      rw [ev, ht x v, norm_mul, norm_pow (_ ^ _), norm_pow (SiegelModularVarieties.aevalIdentity_3 N S x)] at w
      refine le_of_mul_le_mul_left (le_trans ?_ w) (pow_pos (norm_pos_iff.2 (pow_ne_zero _ (h2 x v).1)) _)
      rw [mul_left_comm, pow_right_comm ‖spanBound N x‖, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) c1 _) (norm_nonneg _)).trans this) _) ε0.le))
    exact ⟨_, ⟨β, o, rfl⟩, _, ⟨x', v', rfl⟩, h.arithmeticActionImpl l2Impl (f2 β) (k1Impl v')⟩
end PureShimura.AdelicGaloisAction.arithmeticActionSubring
namespace MixedShimura.NumberFieldValuationCondition_2
open PureShimura MvPolynomial Finset
theorem hsmImpl {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (fun i => s * x i) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, mul_sum]
  exact sum_congr rfl fun m u => by
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    rw [← h (mem_support_iff.1 u), mul_left_comm, Finsupp.weight_apply]; simp [Finsupp.sum]
theorem isHomogeneousInProof_18 {κ : Type} {n d : ℕ} {f : Fin n → MvPolynomial κ ℂ} (h : ∀ i, (f i).IsHomogeneous d) : (∏ i, f i).IsHomogeneous (n * d) := by
  simpa using IsHomogeneous.prod univ f (fun _ => d) fun i _ => h i
theorem infinitePlaceInProof_23 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (wp : AdelicGaloisAction.SubgroupZModCondition_3) (wz : AdelicGaloisAction.SubgroupSubmoduleCondition_2) (st : SiegelModularVarieties.SubgroupOverCondition) (j2Impl : SiegelModularVarieties.SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (matrixInProof_8 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSymCondition) (isHomogeneousIdentity : SymplecticEmbeddingZilberPink.MatrixIsHomogeneousCondition) :
    InfinitePlaceSubgroupZModCondition := fun g => (a.b.extInProof_13 g).imp fun _ h => ⟨h.1, fun M m0 l r 𝔲 𝒟 maxLeMaxRightMap B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := h.2 M m0 l
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := AdelicGaloisAction.arithmeticActionSubring.spanBoundGt a.G.f.submoduleMatrix_17 st a.G.f.conjInProof_40 j2Impl matrixInProof_8 isHomogeneousIdentity x.existsIdealSpan x.lv B.singleIdentity_6 maxLeMaxRightMap G.maxIdentity
  obtain ⟨k', w'⟩ := AdelicGaloisAction.DeprecatedSepTheory.existsSubMembership_4 x.loc b m0 maxLeMaxRightMap
  obtain ⟨_, w⟩ := wp _ _ _ _ B.prodIdentity_2 _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 maxLeMaxRightMap).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [arithmeticAction]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (OptimalSubvarieties.rankLeMinpoly q.1) ∈ B.DsImpl.X := fun q u => B.singleIdentity_6.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.filterInProof_4 q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.prodIdentity_2.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, g0Impl, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [OptimalSubvarieties.DegreeSumCondition, OptimalSubvarieties.inlIdentity])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have k1Impl : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = SiegelModularVarieties.spanBound M (OptimalSubvarieties.rankLeMinpoly q.1) c * γ.prod fun k e => OptimalSubvarieties.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have k2Impl : ∀ q ∈ B.X r, (H (B.π (OptimalSubvarieties.rankLeMinpoly q.1)) ^ k') ^ d * eval (SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => OptimalSubvarieties.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (AdelicGaloisAction.intermediateFieldIdentity B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, SiegelModularVarieties.spanBound M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.filterInProof_4 q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← hsmImpl hP, ← hsmImpl hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [SubmoduleFinAttributeCandData.intermediateFieldIdentity, AdelicGaloisAction.intermediateFieldIdentity, SubmoduleFinAttributeCandData.filterInProof_4, AdelicGaloisAction.degreeOfEqMinpoly, prod_mul_distrib, k1Impl q u, show (t fun i => B.π (OptimalSubvarieties.rankLeMinpoly q.1) i) = OptimalSubvarieties.rankLeMinpoly q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at k2Impl
  have q0 : eval (SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ θ p) Q = 0 := v (fun q => eval (SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (isHomogeneousInProof_18 fun _ => isHomogeneousInProof_18 fun _ =>
    isHomogeneousInProof_18 fun _ => isHomogeneous_X _ _).mul (isHomogeneousInProof_18 fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((k2Impl q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((k2Impl p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (g0Impl k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))⟩
theorem powDvdEval (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (st : SiegelModularVarieties.SubgroupOverCondition) (j2Impl : SiegelModularVarieties.SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (matrixInProof_8 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSymCondition) (isHomogeneousIdentity : SymplecticEmbeddingZilberPink.MatrixIsHomogeneousCondition) : InfinitePlaceSubgroupZModCondition :=
  infinitePlaceInProof_23 a x y.wp y.wz st j2Impl matrixInProof_8 isHomogeneousIdentity
end MixedShimura.NumberFieldValuationCondition_2
