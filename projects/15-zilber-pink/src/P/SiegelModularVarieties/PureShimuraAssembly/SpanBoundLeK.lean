import P.InvariantKernelsAndNorms.WeightFiltrations.SubmoduleSubmoduleSubMembership
import P.PureShimuraVarieties.ShimuraDatumOperations.PullCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.Y
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties (ex)
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition SubfieldCountableCondition EqvSymCondition)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 subalgebraIffAnalyticAt)
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum mulEqArithmeticAction)

structure HasDerivAtCondition (D : Dt) (M : ℕ) (S : Set (MatrixMvPolynomialCondition D.n ℝ)) (N : ℕ) where
  K : Set (Fin N → ℂ)
  O : Set (Fin N → ℂ)
  G : Set (Fin N → ℂ)
  π : (Fin N → ℂ) → MatrixMvPolynomialCondition D.n ℝ
  l : (Fin N → ℂ) → ℂ
  k : ℕ
  f : MatrixMvPolynomialCondition D.n ℝ → ℂ
  ε : ℝ
  top : IsCompact K ∧ IsOpen O ∧ K ⊆ O ∧ O ⊆ closure G ∧ ∀ p ∈ G, l p ≠ 0 ∧ π p ∈ S
  ext : ∀ k f, D.subringInProof_4 M k f → ∃ F, AnalyticOnNhd ℂ F O ∧ (∀ p ∈ G, F p = l p ^ k * f (π p)) ∧ (LinearIndependentEvalCondition D k f → ∀ p ∈ O \ G, F p = 0)
  low : 0 < k ∧ D.subringInProof_4 M k f ∧ 0 < ε ∧ ∀ p ∈ K ∩ G, ε ≤ ‖l p ^ k * f (π p)‖
variable {D : Dt} {M N : ℕ} {S : Set (MatrixMvPolynomialCondition D.n ℝ)}
def HasDerivAtCondition.MvPolynomialSubmoduleSubgroupData (c : HasDerivAtCondition D M S N) (x : MatrixMvPolynomialCondition D.n ℝ) : Prop :=
  ∃ p ∈ c.K ∩ c.G, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ k f, D.subringInProof_4 M k f → f x = μ ^ k * f (c.π p)

theorem detLog (ch : EqvSymCondition) (auImpl : SubfieldCountableCondition) (rangeLeStar : PureShimura.N.NumberFieldSubmoduleCondition) (subringInProof_84 : MinpolyIdentitySliceCondition) (addBound_3 : F.LieSubmoduleCondition) (cn : BasisAevalIdentityCondition) (matrixInProof_30 : IsCompactIsOpenCondition) (M0 : 0 < M) (a : D.IsCompactIndLinearIndependentYData) {U x₀}
    (h : D.SubSubmoduleCondition U x₀) (hN : ∀ j, zeroLocusGt (a.N j) ∈ U) {k₀ f₀} (mvPolynomialInProof : 0 < k₀) (hf : D.subringInProof_4 M k₀ f₀) (lw : SubmoduleCondition a k₀ f₀)
    (e1 : D.submoduleSubmodule U x₀ = S) (e2 : D.minpolyIdentity U x₀ = N) : ∃ c : HasDerivAtCondition D M S N, ∀ᶠ x in 𝓝[S] x₀, x ∈ a.K → ∀ z y,
      (∀ j, 0 ≤ (z j).im) → D.subringInProof_7 (a.subringExt z) x y → c.MvPolynomialSubmoduleSubgroupData y := by
  obtain ⟨k, ξ, s1, s2, s3Impl, s4Impl⟩ := subringInProof_84 D a U x₀ h hN
  subst e1
  obtain rfl := s1.trans e2
  have hx := h.1
  obtain ⟨η, hValuePos_3, O, isOpenInProof_34, x1, x2Impl, powBoundInProof_2⟩ := matrixInProof_30 D M a {x₀} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  have sl : ∀ s : Fin k → ℂ, ∑ i, s i • ξ i ∈ D.slice U x₀ := fun s => sum_mem fun i _ => Submodule.smul_mem _ _ (s2 i)
  have pp : ∀ s : Fin k → ℂ, D.pm x₀ *ᵥ ∑ i, s i • ξ i = ∑ i, s i • ξ i := fun s => by
    obtain ⟨v, e⟩ := (sl s).2
    rw [← e, mulVecLin_apply, mulVec_mulVec]; exact congrArg (· *ᵥ v) (PureShimura.N.AddEqOfEqSubTransposePowTheory.idealSpanIdentity_2 (PureShimura.N.AddEqOfEqSubTransposePowTheory.expIdentity hx))
  have ga : ∀ s : Fin k → ℂ, IsUnitCondition D (D.e2 (∑ i, s i • ξ i)) := fun s => (auImpl D).1 _ (((auImpl D).2.2 _ hx).2.1 _ (pp s))
  have t0 : ComapIdentitySubmoduleCondition D (D.e2 (∑ i, (0 : Fin k → ℂ) i • ξ i)) x₀ x₀ := ⟨hx, by simp [oneIdentity_12]⟩
  obtain ⟨-, -, prodEqMul⟩ := matrixEqExp auImpl rangeLeStar hx (ElimSubmonoidCondition.e2 (D := D) (ElimSubmonoidCondition.prodIdentity_3 (subalgebraIffAnalyticAt.2 (analyticAt_id (z := 0))) ξ)) ga t0
  obtain ⟨xs, hxs⟩ : ∃ xs : (Fin k → ℂ) → MatrixMvPolynomialCondition D.n ℝ, ∀ s, epsilonEpsilonSpec x₀ (D.e2 (∑ i, s i • ξ i)) = xs s := ⟨_, fun _ => rfl⟩
  simp only [id, hxs] at prodEqMul
  have maxLeMaxRightMap : ∀ᶠ s in 𝓝 0, xs s ∈ D.submoduleSubmodule U x₀ ∧ ComapIdentitySubmoduleCondition D (D.e2 (∑ i, s i • ξ i)) x₀ (xs s) :=
    ((tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' (f := fun s : Fin k → ℂ => ∑ i, s i • ξ i) (by fun_prop) 0 _
      (by simp [coeffEqZero]), Eventually.of_forall pp⟩).eventually
        ((((ch D).1 _ hx).2 _ hx).2.2.2 _ self_mem_nhdsWithin)).mono fun s ⟨x, m, e⟩ => by
      have t : ComapIdentitySubmoduleCondition D (D.e2 (∑ i, s i • ξ i)) x₀ x := e ▸ (((ch D).1 _ hx).2 _ m).2.1
      rw [← hxs, trdegIdentity auImpl hx (ga s) t]
      exact ⟨((addBound_3 D U x₀ h).2.2.2.2.2.1 x m).2 (e ▸ sl s), t⟩
  obtain ⟨r, tendstoGtAtTop, hr⟩ := eventually_nhds_iff_ball.1 (maxLeMaxRightMap.and (prodEqMul.eventually_analyticAt.and (prodEqMul.continuousAt.eventually_mem
    (isOpenInProof_34.mem_nhds (x1 ⟨_, rfl, by rw [← hxs, trdegIdentity auImpl hx (ga 0) t0]⟩)))))
  have realInProof_37 : Real.exp (Real.pi * (η / 2) / M) < Real.exp (Real.pi * η / M) := by
    have := Real.pi_pos
    gcongr; linarith
  have impCastHomEq : 1 ≤ Real.exp (Real.pi * (η / 2) / M) := Real.one_le_exp (by positivity)
  have hStabEqIdentity := fun q => stabEq M0 (m := a.m) (η := η) (q := q)
  have ackBound_4 := Real.exp_pos (Real.pi * η / M)
  generalize Real.exp (Real.pi * η / M) = ρ at powBoundInProof_2 realInProof_37 hStabEqIdentity ackBound_4
  obtain ⟨δ, δ0, rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ r = δ * ρ := ⟨r / ρ, by positivity, by field_simp⟩
  obtain ⟨q, hq⟩ : ∃ q : (Fin (a.m + k) → ℂ) → Fin a.m → ℂ, q = fun (p : Fin (a.m + k) → ℂ) j => p (Fin.castAdd k j) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = fun (p : Fin (a.m + k) → ℂ) (j : Fin k) => (δ : ℂ) * p (Fin.natAdd a.m j) := ⟨_, rfl⟩
  have mulSumProdUnivTwo : ∀ p ∈ ball 0 ρ, q p ∈ ball 0 ρ := fun p m => mem_ball_zero_iff.2 ((pi_norm_lt_iff ackBound_4).2 fun j =>
    hq ▸ (norm_le_pi_norm p _).trans_lt (mem_ball_zero_iff.1 m))
  have bs := fun p (m : p ∈ ball 0 ρ) => hr (s p) (mem_ball_zero_iff.2 ((pi_norm_lt_iff tendstoGtAtTop).2 fun j => by
    rw [hs, norm_mul, norm_real, Real.norm_of_nonneg δ0.le]
    exact mul_lt_mul_of_pos_left ((norm_le_pi_norm p _).trans_lt (mem_ball_zero_iff.1 m)) δ0))
  have tr := fun p (m : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}) => epsilonSpecOfReal (x2Impl _ (bs p m.1).1.1.1 (bs p m.1).2.2
    (fun j => logLeNatAbs M (q p j)) fun j => hStabEqIdentity _ (mulSumProdUnivTwo p m.1) (m.2 j))
  have ne := fun p (m : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}) =>
    ((cn D).1 _ (subringExt_2 auImpl a _) _ (bs p m.1).1.1.1 _ (tr p m)).1
  have pj : ∀ i p, AnalyticAt ℂ (fun p : Fin (a.m + k) → ℂ => p i) p := fun i p =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt p
  have aMembership : ∀ p, AnalyticAt ℂ q p := fun p => hq ▸ analyticAt_pi_iff.2 fun j => pj _ p
  have as : ∀ p, AnalyticAt ℂ s p := fun p => hs ▸ analyticAt_pi_iff.2 fun j => analyticAt_const.mul (pj _ p)
  have ex' : ∀ k f, D.subringInProof_4 M k f → ∃ F, (AnalyticOnNhd ℂ F (ball 0 ρ) ∧ (∀ p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}, F p =
      (D.castGt (D.e2 (a.subringExt fun j => logLeNatAbs M (q p j))) (xs (s p)))⁻¹ ^ k * f (epsilonEpsilonSpec (xs (s p)) (D.e2 (a.subringExt fun j => logLeNatAbs M (q p j))))) ∧
      (LinearIndependentEvalCondition D k f → ∀ p ∈ ball 0 ρ \ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}, F p = 0)) ∧ ∀ p ∈ ball 0 ρ, ∀ z y, (∀ j, -η < (z j).im) →
        (q p = fun j => ex (z j / (2 * M))) → D.subringInProof_7 (a.subringExt z) (xs (s p)) y →
          F p * D.castGt (D.e2 (a.subringExt z)) (xs (s p)) ^ k = f y := fun k f hf => by
    obtain ⟨Θ, b1Impl, b2Impl, b3Impl⟩ := powBoundInProof_2 k f hf
    refine ⟨Θ ∘ fun p => (q p, D.co D.y₀ (xs (s p))), ⟨fun p m => ?_, fun p m => ?_, fun c p m =>
      b3Impl c (q p, _) ⟨mulSumProdUnivTwo p m.1, (bs p m.1).2.2⟩ (by_contra fun n => m.2 ⟨m.1, not_exists.1 n⟩)⟩, fun p m z y hz e t => ?_⟩
    · exact (b1Impl _ (Set.mk_mem_prod (mulSumProdUnivTwo p m) (bs p m).2.2)).comp_of_eq ((aMembership p).prod ((bs p m).2.1.comp (as p))) rfl
    · rw [Function.comp_apply, ← b2Impl _ (bs p m.1).1.1.1 (bs p m.1).2.2 (fun j => logLeNatAbs M (q p j)) _
        (fun j => hStabEqIdentity _ (mulSumProdUnivTwo p m.1) (m.2 j)) (tr p m), inv_pow, mul_comm,
        mul_inv_cancel_right₀ (pow_ne_zero _ (ne p m))]
      simp only [mulEqQ_2 M0 (m.2 _)]
    · rw [Function.comp_apply, e]; exact b2Impl _ (bs p m).1.1.1 (bs p m).2.2 z y hz t
  obtain ⟨F₀, ⟨f1, f2, -⟩, f3Impl⟩ := ex' _ _ hf
  obtain ⟨ε, ε0, lw⟩ := lw
  obtain ⟨B, b, constantZeroImpl, hB⟩ := castGtNonneg a cn
  have B1Impl : 0 < (B * (1 + η) ^ b + 1) ^ k₀ := by positivity
  have cbImpl := closedBall_subset_ball (x := (0 : Fin (a.m + k) → ℂ)) realInProof_37
  refine ⟨⟨closedBall 0 _ ∩ F₀ ⁻¹' {w | ε / (B * (1 + η) ^ b + 1) ^ k₀ ≤ ‖w‖}, _, _, _, _, k₀, f₀, _,
    ⟨(isCompact_closedBall _ _).of_isClosed_subset ((f1.continuousOn.mono cbImpl).preimage_isClosed_of_isClosed
      isClosed_closedBall (isClosed_le continuous_const continuous_norm)) Set.inter_subset_left, isOpen_ball,
      Set.inter_subset_left.trans cbImpl, fun p m => ?_, fun p m => ⟨inv_ne_zero (ne p m), s3Impl _ _ _ (bs p m.1).1.1 (tr p m)⟩⟩,
    fun k f hf => (ex' k f hf).imp fun _ => And.left, mvPolynomialInProof, hf, div_pos ε0 B1Impl, fun p m => f2 p m.2 ▸ m.1.2⟩, ?_⟩
  · have t := (isHomogeneousMemAlgebraMap p 1).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine mem_closure_of_tendsto t ?_
    filter_upwards [t.eventually (isOpen_ball.mem_nhds m), eventually_all.2 fun j => addNeZero_10 (p j)] with u a b
    exact ⟨a, fun j => by simpa [hq] using b _⟩
  filter_upwards [s4Impl _ (ball_mem_nhds 0 (lt_min (half_pos hValuePos_3) δ0))] with x ⟨w, hw, t1⟩ algebraMapRatFunc z y hz t2
  obtain ⟨w1Impl, w2Impl⟩ := lt_min_iff.1 (mem_ball_zero_iff.1 hw)
  replace w1Impl := (norm_fst_le w).trans_lt w1Impl
  have i1Impl : ∀ j, -(η / 2) < ((z + w.1) j).im := fun j => by
    have := (abs_lt.1 (((abs_im_le_norm _).trans (norm_le_pi_norm w.1 j)).trans_lt w1Impl)).1
    rw [Pi.add_apply, add_im]; linarith [hz j]
  obtain ⟨p, hp⟩ : ∃ p, p = Fin.append (fun j => ex ((z + w.1) j / (2 * M))) fun j => w.2 j / δ := ⟨_, rfl⟩
  have p1 : q p = fun j => ex ((z + w.1) j / (2 * M)) := by simp only [hq, hp, Fin.append_left]
  have p2 : s p = w.2 := by simp only [hs, hp, Fin.append_right, mul_div_cancel₀ _ (ofReal_ne_zero.2 δ0.ne')]
  have p3Impl : p ∈ closedBall 0 (Real.exp (Real.pi * (η / 2) / M)) := mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 (Fin.addCases (fun j => by
      rw [hp, Fin.append_left]; exact ((expIff_3 M0 _).2 (i1Impl j)).le) fun j => by
      rw [hp, Fin.append_right, norm_div, norm_real, Real.norm_of_nonneg δ0.le]
      exact (div_le_one_of_le₀ (((norm_le_pi_norm w.2 j).trans (norm_snd_le w)).trans w2Impl.le) δ0.le).trans impCastHomEq))
  have primrecGtPair : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0} := ⟨cbImpl p3Impl, fun j => by rw [p1]; exact exp_ne_zero _⟩
  obtain ⟨⟨⟨minInProof, -⟩, t3Impl⟩, -⟩ := bs p primrecGtPair.1
  rw [← p2, ← mulIdentity_6 auImpl hx (ga _) t3Impl (subringExt_2 auImpl a _)] at t1
  have univPiFinset : D.subringInProof_7 (a.subringExt (z + w.1)) (xs (s p)) y := by
    have := (mulIdentity_6 auImpl minInProof (subringExt_2 auImpl a _) t1 (subringExt_2 auImpl a z)).1 t2
    rwa [← (auImpl D).2.1] at this
  have i2Impl : ∀ j, -η < ((z + w.1) j).im := fun j => by linarith [i1Impl j]
  refine ⟨p, ⟨⟨p3Impl, (div_le_iff₀ B1Impl).2 ?_⟩, primrecGtPair⟩, _, mul_ne_zero (inv_ne_zero (ne p primrecGtPair))
    ((cn D).1 _ (subringExt_2 auImpl a _) _ minInProof _ univPiFinset).1, fun k f hf => ?_⟩
  · have := lw x algebraMapRatFunc z y hz t2
    rw [← f3Impl p primrecGtPair.1 _ y i2Impl p1 univPiFinset, (auImpl D).2.1, ((cn D).1 _ (subringExt_2 auImpl a _) _ minInProof _ t1).2.1, norm_mul, norm_pow, norm_mul,
      mul_pow, mul_comm (_ ^ k₀), ← mul_assoc] at this
    refine (le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 ((cn D).1 _ (subringExt_2 auImpl a _) _ t1.1 _ t2).1) _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hB _ _ minInProof).trans ?_) _) (norm_nonneg _))
    exact le_add_of_le_of_nonneg (by gcongr; linarith) zero_le_one
  · obtain ⟨F, ⟨-, g2, -⟩, continuousLinearMapInProof⟩ := ex' k f hf
    rw [← continuousLinearMapInProof p primrecGtPair.1 _ y i2Impl p1 univPiFinset, g2 p primrecGtPair, mul_pow, mul_right_comm]

def submoduleInProof_630 (subringInProof_501 : SubalgebraCastGtCondition) (D : Dt) (M k : ℕ) : Submodule ℂ (MatrixMvPolynomialCondition D.n ℝ → ℂ) where
  carrier := {f | D.subringInProof_4 M k f}
  add_mem' a b := (subringInProof_501 D).1.elim fun 𝓜 h => ⟨(h _).1 (add_mem ((h _).2 a.1) ((h _).2 b.1)), fun γ g y m => by
    rw [Pi.add_apply, Pi.add_apply, a.2 γ g y m, b.2 γ g y m, mul_add]⟩
  zero_mem' := (subringInProof_501 D).1.elim fun 𝓜 h => ⟨(h _).1 (zero_mem _), fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' c _ a := (subringInProof_501 D).1.elim fun 𝓜 h => ⟨(h _).1 (𝓜.smul_mem ((h _).2 a.1) c), fun γ g y m => by
    rw [Pi.smul_apply, Pi.smul_apply, a.2 γ g y m, mul_smul_comm]⟩
def spanBoundLeK (D : Dt) (k : ℕ) : Submodule ℂ (MatrixMvPolynomialCondition D.n ℝ → ℂ) where
  carrier := {f | ∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → LinearIndependentEvalCondition D k (idealInProof D γ k f)}
  add_mem' a b γ g c x hx j y h := by
    simpa only [idealInProof, Pi.add_apply, add_div, add_zero] using (a γ g c x hx j y h).add (b γ g c x hx j y h)
  zero_mem' γ _ c x _ j y _ := by simpa only [idealInProof, Pi.zero_apply, zero_div] using tendsto_const_nhds
  smul_mem' r _ a γ g c x hx j y h := by
    simpa only [idealInProof, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_zero] using (a γ g c x hx j y h).const_mul r
theorem subringGtMul (subringInProof_501 : SubalgebraCastGtCondition) {k k' f f'} (a : D.subringInProof_4 M k f) (b : D.subringInProof_4 M k' f') : D.subringInProof_4 M (k + k') (f * f') :=
  (subringInProof_501 D).1.elim fun 𝓜 h => ⟨(h _).1 (mul_mem ((h _).2 a.1) ((h _).2 b.1)), fun γ g y m => by
    rw [Pi.mul_apply, Pi.mul_apply, a.2 γ g y m, b.2 γ g y m, pow_add, mul_mul_mul_comm]⟩
theorem subringGtPow (subringInProof_501 : SubalgebraCastGtCondition) {k f} (a : D.subringInProof_4 M k f) (d : ℕ) : D.subringInProof_4 M (k * d) (f ^ d) :=
  (subringInProof_501 D).1.elim fun 𝓜 h => ⟨(h _).1 (pow_mem ((h _).2 a.1) d), fun γ g y m => by
    rw [Pi.pow_apply, Pi.pow_apply, a.2 γ g y m, mul_pow, pow_mul]⟩
theorem imageIdCongr (cn : BasisAevalIdentityCondition) {k f} (h : f ∈ spanBoundLeK D k) : LinearIndependentEvalCondition D k f := fun a x hx j y hy => by
  have i : ArithmeticActionCondition_2 D.L D.y₀ 1 := ⟨fun x => by simp, by rw [funext arithmeticActionEqX_3]; exact Set.image_id' _⟩
  refine (h 1 i a x hx j y hy).congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  obtain ⟨n, c, -⟩ := (cn D).1 _ (mulEqArithmeticAction i).1 _ (hy t ht).1 _ ((mulEqArithmeticAction i).2.2 _ (hy t ht).1)
  have := c (adjoinEqA D 1)
  rw [show adjoinEqA D 1 * adjoinEqA D 1 = adjoinEqA D 1 from (L.idealIdentityIdentity_2 1 1).symm.trans (by rw [mul_one]; rfl), arithmeticActionEqX_3] at this
  beta_reduce
  rw [idealInProof, arithmeticActionEqX_3, ← mul_left_cancel₀ n ((mul_one _).trans this), one_pow, div_one]

theorem redSubring : CanonicalHeightsSubmoduleCondition := by
  intro red ch auImpl rangeLeStar subringInProof_84 lv addBound_3 dimInProof_3 mulVecLinArithmeticAction submoduleInProof_37 cn subringInProof_501 bp matrixInProof_30 D M U y M0 _ h
  classical
  obtain ⟨𝒞, c1, c2, c3Impl⟩ := redSubMembership red auImpl lv mulVecLinArithmeticAction submoduleInProof_37 cn subringInProof_501 bp D M U y M0 h
  have : ∀ a ∈ 𝒞, ∃ 𝒜 : Set (HasDerivAtCondition D M (D.submoduleSubmodule U y) (D.minpolyIdentity U y)), 𝒜.Finite ∧ ∀ x ∈ a.K, ∀ z w, (∀ j, 0 ≤ (z j).im) →
      D.subringInProof_7 (a.subringExt z) x w → ∃ c ∈ 𝒜, c.MvPolynomialSubmoduleSubgroupData w := fun a ha => by
    obtain ⟨b1Impl, b2Impl, k, f, mvPolynomialInProof, hf, lw⟩ := c3Impl a ha
    refine a.existsValuationSubringAlgebraMap.1.induction_on (p := fun T => ∃ 𝒜 : Set (HasDerivAtCondition D M (D.submoduleSubmodule U y) (D.minpolyIdentity U y)), 𝒜.Finite ∧ ∀ x ∈ T,
      ∀ (z : Fin a.m → ℂ) w, (∀ j, 0 ≤ (z j).im) → D.subringInProof_7 (a.subringExt z) x w → ∃ c ∈ 𝒜, c.MvPolynomialSubmoduleSubgroupData w)
      ⟨∅, Set.finite_empty, fun _ m => m.elim⟩
      (fun _ _ s ⟨𝒜, u, v⟩ => ⟨𝒜, u, fun x m => v x (s m)⟩) (fun _ _ ⟨𝒜, u, v⟩ ⟨𝒜', u', v'⟩ => ⟨_, u.union u',
        fun x m z w i t => m.elim (fun m => (v x m z w i t).imp fun _ e => ⟨.inl e.1, e.2⟩)
          fun m => (v' x m z w i t).imp fun _ e => ⟨.inr e.1, e.2⟩⟩) fun x m => ?_
    obtain ⟨n, d⟩ := (dimInProof_3 D U y h).1 x (b1Impl m)
    obtain ⟨c, hc⟩ := detLog ch auImpl rangeLeStar subringInProof_84 addBound_3 cn matrixInProof_30 M0 a n b2Impl mvPolynomialInProof hf lw (S := D.submoduleSubmodule U y) (Set.ext fun w => and_congr_right
      fun _ => by rw [← (submoduleInProof_2 U).add_mem_iff_left (b1Impl m).2, sub_add_sub_cancel]) d
    exact ⟨_, (hc.filter_mono (nhdsWithin_mono _ b1Impl)).and self_mem_nhdsWithin, {c}, Set.finite_singleton c,
      fun x m z w i t => ⟨c, rfl, m.1 m.2 z w i t⟩⟩
  choose! 𝒜 a1 a2 using this
  have := (c1.biUnion a1).fintype
  obtain ⟨k, hk⟩ : ∃ k, k = ∏ c : ↥(⋃ a ∈ 𝒞, 𝒜 a), c.1.k := ⟨_, rfl⟩
  choose d hd using fun c : ↥(⋃ a ∈ 𝒞, 𝒜 a) => (hk ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ c) : c.1.k ∣ k)
  let e := Fintype.equivFin ↥(⋃ a ∈ 𝒞, 𝒜 a)
  let ρ := LinearMap.funLeft ℂ ℂ (Subtype.val : D.submoduleSubmodule U y → _)
  obtain ⟨π, hπ⟩ : ∃ π : HasDerivAtCondition D M (D.submoduleSubmodule U y) (D.minpolyIdentity U y) → _ → D.submoduleSubmodule U y, ∀ c, ∀ p ∈ c.G, (π c p).1 = c.π p :=
    ⟨fun c p => if m : p ∈ c.G then ⟨_, (c.top.2.2.2.2 p m).2⟩ else ⟨y, h.1, by simp⟩, fun c p m => by simp only [dif_pos m]⟩
  refine ⟨k, ⟨fun j => (submoduleInProof_630 subringInProof_501 D M (k * j)).map ρ, fun j => (submoduleInProof_630 subringInProof_501 D M (k * j) ⊓ spanBoundLeK D (k * j)).map ρ, ↥(⋃ a ∈ 𝒞, 𝒜 a),
    inferInstance, fun c => c.1.K, fun c => c.1.O, fun c => c.1.G, fun c => π c.1, fun c p => c.1.l p ^ k, _,
    fun i => ρ ((e.symm i).1.f ^ d (e.symm i)), ⟨⟨_, subringGtPow subringInProof_501 (submoduleInProof_630 subringInProof_501 D M k).zero_mem 0, rfl⟩, fun i => ⟨_, ?_, rfl⟩⟩,
    fun c => ⟨c.1.top.1, c.1.top.2.1, c.1.top.2.2.1, c.1.top.2.2.2.1, fun p m => pow_ne_zero _ (c.1.top.2.2.2.2 p m).1⟩,
    fun c j φ hφ => ?_, fun x => ?_, ?_⟩, hk ▸ Finset.prod_pos fun c _ => c.1.low.1, fun j φ =>
      ⟨exists_congr fun f => and_congr_right fun _ => eq_comm, exists_congr fun f => and_assoc.trans
        (and_congr_right fun _ => and_congr_right fun _ => eq_comm)⟩⟩
  · have := subringGtPow subringInProof_501 (e.symm i).1.low.2.1 (d (e.symm i))
    rwa [← hd, ← mul_one k] at this
  · obtain ⟨f, f1, f2, rfl⟩ : ∃ f, D.subringInProof_4 M (k * j) f ∧ (φ ∈ (submoduleInProof_630 subringInProof_501 D M (k * j) ⊓ spanBoundLeK D (k * j)).map ρ →
        LinearIndependentEvalCondition D (k * j) f) ∧ ρ f = φ := by
      by_cases c : φ ∈ (submoduleInProof_630 subringInProof_501 D M (k * j) ⊓ spanBoundLeK D (k * j)).map ρ
      · exact c.imp fun f m => ⟨m.1.1, fun _ => imageIdCongr cn m.1.2, m.2⟩
      · exact hφ.imp fun f m => ⟨m.1, fun n => absurd n c, m.2⟩
    obtain ⟨F, g1, g2, continuousLinearMapInProof⟩ := c.1.ext _ f f1
    exact ⟨F, g1, fun p m => by rw [g2 p m.2, pow_mul, ← hπ _ p m.2]; rfl, fun m => continuousLinearMapInProof (f2 m)⟩
  · obtain ⟨γ, g, a, ha, t, t0, x', m, tr⟩ := c2 x.1 x.2
    obtain ⟨c, hc, p, hp, μ, valueNeZero_2, hμ⟩ := a2 a ha x' m _ _ (fun j => by simpa using t0 j) tr
    have i := mulEqArithmeticAction (((lv D M).1 γ).1 g).1
    have n := ((cn D).1 _ i.1 _ x.2.1 _ (i.2.2 _ x.2.1)).1
    refine ⟨⟨c, Set.mem_biUnion ha hc⟩, p, hp, (μ / D.castGt (adjoinEqA D γ) x.1) ^ k, pow_ne_zero _ (div_ne_zero valueNeZero_2 n), ?_⟩
    rintro j _ ⟨f, hf, rfl⟩
    change f x.1 = _ * f (π c p).1
    rw [hπ c p hp.2, ← pow_mul, div_pow, div_mul_eq_mul_div, ← hμ _ f hf, hf.2 γ g _ x.2.1]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ n)).symm
  · obtain ⟨ε, e1, e0⟩ := (((eventually_all.2 fun c : ↥(⋃ a ∈ 𝒞, 𝒜 a) => eventually_le_nhds
      (pow_pos c.1.low.2.2.1 (d c))).filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
    refine ⟨ε, e0, fun c p m => (e1 c).trans ((pow_le_pow_left₀ c.1.low.2.2.1.le (c.1.low.2.2.2 p m) _).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (e c)) (norm_nonneg _))))⟩
    rw [← norm_pow, mul_pow, ← pow_mul, ← hd, norm_mul, ← hπ _ p m.2, e.symm_apply_apply]; rfl

theorem addBoundVarAtlas : SubmoduleCanonicalHeightsCondition := by
  intro addBound_3 subringInProof_501 psImpl varAtlas zilberPinkConjectureEqToL D M U y M0 M3Impl h
  obtain ⟨k, A, mvPolynomialInProof, hA⟩ := varAtlas D M U y M0 M3Impl h
  obtain ⟨C, hC⟩ := zilberPinkConjectureEqToL _ _ A
  obtain ⟨g, O, hO, -, p⟩ := psImpl D M M0 M3Impl y h.1
  obtain ⟨E, e1, e2, -⟩ := p _ (subringGtPow subringInProof_501 (submoduleInProof_630 subringInProof_501 D M 0).zero_mem 0).1
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 (e1.and ((e2.tendsto_at (mem_of_mem_nhdsWithin h.1 hO)).eventually_ne one_ne_zero))
  refine ⟨C * (k₀ + 1) ^ D.minpolyIdentity U y, fun w ι _ f hf li => ?_⟩
  obtain ⟨w', e, hw⟩ : ∃ w', w + w' = k * (w + k₀) ∧ k₀ ≤ w' := by
    have := Nat.le_mul_of_pos_left (w + k₀) mvPolynomialInProof
    exact ⟨k * (w + k₀) - w, by omega, by omega⟩
  obtain ⟨⟨b1Impl, -⟩, b2Impl⟩ := hk w' hw
  have := (hC (w + k₀)).1
  have : LinearIndependent ℂ fun i => (⟨_, (hA _ _).1.2 ⟨_, e ▸ subringGtMul subringInProof_501 (hf i) b1Impl, rfl⟩⟩ : A.R (w + k₀)) :=
    Fintype.linearIndependent_iff.2 fun c hc => Fintype.linearIndependent_iff.1 li c (funext fun x => by
      have := ((addBound_3 D U y h).2.2.2.2.2.2.2.1 (∑ i, c i • f i) _
        (sum_mem fun i _ => (submoduleInProof_630 subringInProof_501 D M w).smul_mem (c i) (hf i)).1.1 b1Impl.1.1 fun x hx => by
          simpa [Finset.sum_mul, mul_assoc] using congrFun (congrArg Subtype.val hc) ⟨x, hx⟩).resolve_right
        (fun z => left_ne_zero_of_mul b2Impl (z y ⟨h.1, by simp⟩)) x.1 x.2
      simpa using this)
  refine this.fintype_card_le_finrank.trans ((hC _).2.1.trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

end PureShimura.AutomorphicForms.Y
