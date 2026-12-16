import P.SiegelSubdomainBounds.SubdomainZilberPink.ToCTransvection
import P.PureShimuraVarieties.GeneralPosition.SubgroupMemPtsCondition
import P.PureShimuraVarieties.ShimuraDatumOperations.FwdE
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.arithmeticActionSubring
open Matrix Complex SymplecticEmbeddingZilberPink.B PureShimura.mvPolynomialInProof_2 Filter Topology Metric
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 toLexInProof submoduleAddSubmonoid SubringIsHomogeneousOneData pNeEval ofRealIdentity den spanBound polynomialMvPolynomial adjoinLeSubmodule IdealIndRenameBindData)
open SiegelModularVarieties.colIdentityMemValuationSubring (fractionRingAlgebraMap matrixIff coreCondition mulEqOne_16)
variable {g : ℕ} {κ : Type}

theorem valuationBound [Fintype κ] {x : κ → ℂ} (h : x ≠ 0) : ∃ c, x c ≠ 0 ∧ ‖x‖ ≤ ‖x c‖ := by
  have : Nonempty κ := (Function.ne_iff.1 h).nonempty
  obtain ⟨c, a⟩ := Finite.exists_max fun i => ‖x i‖
  have b := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 a
  exact ⟨c, norm_pos_iff.1 ((norm_pos_iff.2 h).trans_le b), b⟩
theorem rtImpl {ε a b : ℝ} {e : ℕ} (e0 : e ≠ 0) (ε0 : 0 < ε) (a0 : 0 ≤ a) (b0Impl : 0 ≤ b) (h : ε * a ^ e ≤ b ^ e) :
    min ε 1 * a ≤ b := le_of_pow_le_pow_left₀ e0 b0Impl (by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right ((pow_le_of_le_one (lt_min ε0 one_pos).le (min_le_right _ _) e0).trans
    (min_le_left _ _)) (by positivity)).trans h)
theorem evalIffAeval {x y : κ → ℂ} {a a' : ℂ} (a0 : a ≠ 0) (a1 : a' ≠ 0) (h : ∀ i, y i * a' = x i * a) : IdealIndRenameBindData x y :=
  ⟨a / a', div_ne_zero a0 a1, funext fun i => show y i = a / a' * x i by rw [div_mul_eq_mul_div, eq_div_iff a1, h, mul_comm]⟩
theorem isHomogeneousEqEval {f : ℂ → κ → ℂ} (G : ℂ → ℂ) (hf : ∀ i, DifferentiableAt ℂ (fun t => f t i) 0) (hg : DifferentiableAt ℂ G 0)
    (g0Impl : G 0 ≠ 0) {s : ℂ} (h : ∀ i, deriv (fun t => f t i * G t) 0 = s * (f 0 i * G 0)) (i : κ) :
    deriv (fun t => f t i) 0 = (s - deriv G 0 / G 0) * f 0 i := by
  have : deriv (fun t => f t i) 0 * G 0 + f 0 i * deriv G 0 = s * (f 0 i * G 0) :=
    ((hf i).hasDerivAt.mul hg.hasDerivAt).deriv.symm.trans (h i)
  refine mul_right_cancel₀ g0Impl ?_
  linear_combination this + f 0 i * div_mul_cancel₀ (deriv G 0) g0Impl
theorem differentiableAtGt_2 {D : Dt} {y f} (a : D.MetricBallCondition y) (h : D.OpensDifferentiableAtToMulData f) : DifferentiableAt ℂ (fun t => f (y t)) 0 :=
  let ⟨_, p, q⟩ := h
  ((p.comp (differentiableOn_pi.2 a.1) fun t u => ⟨_, a.2.1 t u, rfl⟩).congr fun t u =>
    q _ (a.2.1 t u)).differentiableAt (ball_mem_nhds 0 one_pos)
theorem comapIffValuation {e : ℕ} (a : ℂ) (x : κ → ℂ) (i c : κ) :
    a * ∏ l, x ((Fin.cons i fun _ => c : Fin (e + 1) → κ) l) = x i * (a * x c ^ e) := by
  simp [Fin.prod_univ_succ, mul_left_comm]

theorem optionEquivLeftEqZero (t0 : SiegelModularVarieties.InlInrCondition_2) (u : ℕ → matrixSymplecticGroup g ℤ) {M : ℕ} (hM : 0 < M) : ∃ (ρ : toLexInProof g M → toLexInProof g M) (ζ : toLexInProof g M → ℂ), ∀ σ x x',
    SiegelModularVarieties.CoreConditionGeneralPosition σ u (2 * M ^ 2) x x' → ∃ k : ℂ, k ≠ 0 ∧ ∀ c, σ (spanBound M x c) = k * (ζ c * spanBound M x' (ρ c)) := by
  have red : ∀ w : idealMvPowerSeries_2 g → ℤ, ∃ (c : toLexInProof g M) (ζ : ℂ), ∀ τ : Pt g, (polynomialMvPolynomial τ fun i => (w i : ℚ) / M) = ζ * spanBound M τ c := by
    intro w
    have a : ∀ i, 0 ≤ w i % M := fun i => Int.emod_nonneg _ (by omega)
    have b : ∀ i, w i % M < M := fun i => Int.emod_lt_of_pos _ (by omega)
    refine ⟨fun i => ⟨(w i % M).toNat, by have := a i; have := b i; omega⟩, _, fun τ =>
      Eq.trans ?_ ((t0 g).1 τ _ fun i => w i / M)⟩
    congr 1; funext i
    have m0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv (w i) M)
    rw [← Int.cast_natCast (w i % M).toNat, Int.toNat_of_nonneg (a i), ← e]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
  choose ρ ζ hρ using fun c : toLexInProof g M => red (u (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ))
  refine ⟨ρ, ζ, fun σ x x' ⟨v, mv, comapIffValuation⟩ => mv.val.imp fun k a => ⟨a.1, fun c => ?_⟩⟩
  have := a.2 M _ (by positivity) dvd_rfl fun i => ((c i : ℕ) : ℤ)
  simp only [Int.cast_natCast] at this
  rw [← hρ, ← SiegelModularVarieties.colIdentityMemValuationSubring.addEqAevalIdentity_2 t0 x' hM (w' := v (2 * M ^ 2) *ᵥ fun i => ((c i : ℕ) : ℤ)) fun i => ?_]
  · exact this
  · rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (comapIffValuation i j).mul_right _
theorem hasDerivAtInProof_3 {M c 𝒯} (B : SiegelModularVarieties.Base g M c 𝒯) {x : ℂ → Fin g → Fin g → ℂ} (d : DifferentiableAt ℂ x 0)
    (m : ∀ᶠ r in 𝓝 (0 : ℂ), of (x r) ∈ pNeEval g) {s : ℂ}
    (h : ∀ i, deriv (fun r => spanBound M (of (x r)) i) 0 = s * spanBound M (of (x 0)) i) : HasDerivAt x 0 0 := by
  have d1 := d.hasDerivAt
  generalize deriv x 0 = Δ at d1
  have m0 := m.self_of_nhds
  have en := fun i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) j
  have subIsSymm : ∀ i j, Δ j i = Δ i j := fun i j =>
    ((en j i).congr_of_eventuallyEq (m.mono fun r u => u.1.apply j i)).unique (en i j)
  have l : HasDerivAt (fun r : ℂ => x 0 + r • Δ) Δ 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const Δ).const_add (x 0)
  have analyticAtInProof : x 0 = x 0 + (0 : ℂ) • Δ := by rw [zero_smul, add_zero]
  have e : ∀ r : ℂ, SubdomainZilberPink.submoduleInProof_10.subIsSymm (x 0 + r • Δ) = of (x 0 + r • Δ) := fun r => Matrix.ext fun i j => by
    have : x 0 j i = x 0 i j := m0.1.apply i j
    simp only [SubdomainZilberPink.submoduleInProof_10.subIsSymm, of_apply, Pi.add_apply, Pi.smul_apply, this, subIsSymm i j]
    ring
  have ev : ∀ᶠ r : ℂ in 𝓝 0, of (x 0 + r • Δ) ∈ pNeEval g :=
    (l.continuousAt.eventually (SubdomainZilberPink.submoduleInProof_10.mvPolynomialIdentity_88 (by rw [e, ← analyticAtInProof]; exact m0))).mono fun r u => e r ▸ u
  obtain rfl : Δ = 0 := B.imm _ m0 (of Δ) s (Matrix.ext subIsSymm) fun i =>
    have f := (B.differentiableAtGtTop i _ m0).hasFDerivWithinAt
    (f.comp_hasDerivAt_of_eq 0 l ev analyticAtInProof).deriv.trans ((f.comp_hasDerivAt 0 d1 m).deriv.symm.trans (h i))
  exact d1

theorem coefficientNormReplace (maxIdentity : SiegelModularVarieties.EtaleCoordinatesIsOpenCondition) (a2 : SiegelModularVarieties.submoduleMatrix_4) (st : SiegelModularVarieties.SubgroupOverCondition) (lc : SiegelModularVarieties.IsCompactSpanBoundCondition) (t0 : SiegelModularVarieties.InlInrCondition_2) (c0 : SiegelModularVarieties.addSubgroupToAffine) (decayLog : SiegelModularVarieties.InlInrCondition_3) (j2Impl : SiegelModularVarieties.SequenceOfBlowupsCondition.NumberFieldIsCMCondition)
    (matrixInProof_8 : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSymCondition) (isHomogeneousIdentity : SymplecticEmbeddingZilberPink.MatrixIsHomogeneousCondition) (fr : SubringAddSubgroupCondition) (lv : F.CanonicalHeightsImpl) : SubgroupMemPtsCondition_2 := fun g D _ π s T is M m0 maxLeMaxRightMap => by
  classical
  obtain ⟨b, rfl, h⟩ := rangeInclusionIdentity s
  have l1 := SiegelModularVarieties.coefficientNormInProof_2
  have l2Impl := SiegelModularVarieties.zmultiplesInProof
  replace is := rangeInclusionIffSubring.1 is
  obtain ⟨N, 𝒯, subsetAdjoinInlMem, lamIdentity⟩ : ∃ N 𝒯, M ∣ N ∧ SiegelModularVarieties.MatrixZModCondition g N 𝒯 :=
    let ⟨M₀, a, q⟩ := maxIdentity g; let ⟨𝒯, r⟩ := q (M₀ * M) (mul_pos a m0) (Dvd.intro _ rfl); ⟨_, 𝒯, Dvd.intro_left _ rfl, r⟩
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
  have le : (adjoinLeSubmodule g N).map Φ ≤ D.subMembership M := by
    rintro _ ⟨β, u, rfl⟩
    refine ((lv D M).1 _).2 ⟨f1 β, expSymIffCardIdentity.2 (((f2 β).polynomialIdentity M).toPIdentity (w' := fractionRingAlgebraMap M β⁻¹.1) (h.injectiveRangeInclusion_2 m0)
      (by rw [← map_mul, mulEqOne_16, map_one]) fun x => ?_)⟩
    rcases B.idealIdentity_2 β u with a | a <;> rw [matrixIff.1 (coreCondition (subsetAdjoinInlMem.mul_left 2) a)] <;> simp
  have nm : ∀ i, (fun y => spanBound N (t y) i) ∈ mvPolynomialInProof_2.minpolyIdentity D := fun i => h.minpolyIdentity ht fr isHomogeneousIdentity (f := fun τ => spanBound N τ i) (B.differentiableAtGtTop i)
    (SubdomainZilberPink.LieMvPolynomialCondition_3.normGt_4 j2Impl matrixInProof_8 _)
  have H0 : ∀ y ∈ D.X, H y ^ (p * e) ≠ 0 ∧ t y ∈ pNeEval g := ind fun τ m => ⟨pow_ne_zero _ (h2 τ m).1, (ht τ m).symm ▸ m⟩
  refine ⟨(adjoinLeSubmodule g N).map Φ, p * e, Fin (r + 1) → toLexInProof g N, inferInstance, fun y I => H y ^ (p * e) * ∏ l, spanBound N (t y) (I l),
    ⟨⟨mul_pos p0 e0, m0, maxLeMaxRightMap, ⟨le, ⟨fun z => ?_⟩⟩, fun I => ⟨mul_mem (pow_mem h1 _) (prodDistinct fun l _ => nm (I l)), ?_⟩⟩,
      ind fun τ m => ind fun τ' m' ⟨z, z0, a⟩ => ?_, fun y a z w => ?_, ind fun τ m => ?_⟩, fun σ y y' u mk => ?_⟩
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
  · obtain ⟨c3Impl, τ, _, w, ⟨τ₁, v, β, m, -, vAddRingChar⟩, -, -, a⟩ := (is σ y y' u).1 mk
    obtain ⟨ρ, ζ, a1⟩ := optionEquivLeftEqZero t0 v inlInr_2
    obtain ⟨ρ', ζ', -, -, a2⟩ := B.mono β⁻¹
    obtain ⟨v', m', lieLeNorm⟩ := (c0 g _ _ _ _ m).1
    have o : 0 < 2 * N ^ 2 := by positivity
    refine ⟨of fun I I' => if (fun l => ρ'.symm (ρ (I l))) = I' then ∏ l, ζ (I l) * ζ' (ρ'.symm (ρ (I l))) else 0, ind fun x' z' => ?_⟩
    obtain ⟨x, matrixInProof_6⟩ := decayLog g _ _ _ _ m' _ o _ (SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionMembership l2Impl β⁻¹ z')
    replace matrixInProof_6 := ((lieLeNorm _ o).2.2 _ _).2 matrixInProof_6
    obtain ⟨k, mvPolynomialInProof, a1⟩ := a1 σ _ _ matrixInProof_6
    obtain ⟨z, z0, a2⟩ := a2 x' z'
    replace z0 : z ≠ 0 := fun y => pow_ne_zero _ (((l2Impl g).2.1 β⁻¹).2 x' z').1 (by rw [← z0, y, zero_pow (by positivity)])
    obtain ⟨v₁, m₁, c₁⟩ := matrixInProof_6
    have e₁ : matrixInProof_97 σ x x' fun K => β.1 * v₁ K := ⟨_, v₁, β, m₁, (SiegelModularVarieties.colIdentityMemValuationSubring.arithmeticActionIdentity_2 l2Impl β z').symm, fun _ _ => rfl⟩
    obtain ⟨u₁, a₁⟩ := e₁.expIdentityLieSub l2Impl c0 decayLog h.toLtImpl
    have k1Impl : ∀ K, K ∣ M → cardIdentity_2 K (u₁ K) = cardIdentity_2 K (u K) := fun K d => by
      have K0 := Nat.pos_of_dvd_of_pos d m0
      have d' : K ∣ 2 * N ^ 2 := (((d.trans subsetAdjoinInlMem).trans (dvd_pow_self N two_ne_zero))).mul_left 2
      obtain ⟨_, i⟩ := e₁.mvPolynomialIdentity l2Impl c0 decayLog K0
      refine (a₁ K K0).toPIdentity (h.injectiveRangeInclusion_2 K0) i ?_
      rw [map_mul, matrixIff.1 (m₁.zModIdentity K _ o d'), matrixIff.1 (coreCondition d' c₁), ← matrixIff.1 (m.zModIdentity K _ o d'), ← map_mul, ← vAddRingChar K K0]
      exact a K K0
    refine ⟨π x, ⟨u₁, (is _ _ _ _).2 ⟨expSymIffCardIdentity.2 ((k1Impl 3 maxLeMaxRightMap).trans (expSymIffCardIdentity.1 c3Impl)), _, _, _, e₁, rfl, rfl, a₁⟩, expSymIffCardIdentity.2 (k1Impl M dvd_rfl)⟩,
      evalIffAeval (pow_ne_zero (p * e) (h2 x' z').1) (mul_ne_zero ((map_ne_zero σ).2 (pow_ne_zero (p * e) (h2 x m₁.src).1))
        (pow_ne_zero (r + 1) (mul_ne_zero mvPolynomialInProof z0))) fun I => ?_⟩
    have a3 : ∀ c, σ (spanBound N x c) = k * z * (ζ c * ζ' (ρ'.symm (ρ c)) * spanBound N x' (ρ'.symm (ρ c))) := fun c => by
      rw [a1, ← ρ'.apply_symm_apply (ρ c), a2, ρ'.apply_symm_apply]
      ring
    simp only [mulVec, dotProduct, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_mul, map_prod,
      ht x' z', ht x m₁.src, a3]
    simp only [Finset.prod_mul_distrib, Fin.prod_const]
    ring

end PureShimura.AdelicGaloisAction.arithmeticActionSubring
