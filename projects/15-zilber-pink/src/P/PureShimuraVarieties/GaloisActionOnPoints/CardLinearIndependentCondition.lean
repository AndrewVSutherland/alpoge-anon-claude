import P.PureShimuraVarieties.HermitianSymmetricDomains.Noeth
import P.InvariantKernelsAndNorms.WeightFiltrations.SubMembershipArithmeticAction

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition
open Matrix Complex Filter Topology Metric
open MvPolynomial (eval)
open SiegelModularVarieties (IdealIndRenameBindData ex)
variable {κ : Type} {N M k k' : ℕ} {D : Dt} {f f' : MatrixMvPolynomialCondition D.n ℝ → ℂ}

def FderivCondition (F : κ → (Fin N → ℂ) → ℂ) (p : Fin N → ℂ) : Prop :=
  ∀ a v, (∀ i, a * F i p + fderiv ℂ (F i) p v = 0) → a = 0 ∧ v = 0

theorem uEqZero_6 [Fintype κ] {Y : Type} {φ : (Fin N → ℂ) → Y} {u : κ → Y → ℂ} {F : κ → (Fin N → ℂ) → ℂ} {p}
    (h : ∀ i, DifferentiableAt ℂ (F i) p) (e : ∀ i, (fun v => u i (φ v)) =ᶠ[𝓝 0] fun v => F i (p + v)) :
    AnalyticAtFderivCondition_2 φ u ↔ FderivCondition F p := by
  have := fderivIdentity_3 (fun i => (e i).differentiableAt_iff.2 ((differentiableAt_comp_add_left p).2 ((add_zero p).symm ▸ h i))) 1
    fun _ => 1
  simp only [one_mul, pow_one, Nat.cast_one, (e _).fderiv_eq, fderiv_comp_add_left, add_zero,
    show ∀ i, u i (φ 0) = F i (p + 0) from fun i => (e i).eq_of_nhds] at this
  simp only [AnalyticAtFderivCondition_2, injective_iff_map_eq_zero, funext_iff (g := (0 : κ → ℂ)), this, Pi.zero_apply]
  exact ⟨fun H a v e => have := H (Fin.cons a v) e; ⟨congrFun this 0, funext fun i => congrFun this i.succ⟩,
    fun H w e => funext (Fin.cases (H _ _ e).1 (congrFun (H _ _ e).2))⟩

abbrev pderivDivisibility (F : Fin (N + 1) → (Fin N → ℂ) → ℂ) (p : Fin N → ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of fun i => Fin.cons (F i p) fun q => fderiv ℂ (F i) p (Pi.single q 1)

theorem subDivisibility_3 {F : Fin (N + 1) → (Fin N → ℂ) → ℂ} {p} : (pderivDivisibility F p).det ≠ 0 ↔ FderivCondition F p := by
  have : ∀ w i, (pderivDivisibility F p *ᵥ w) i = w 0 * F i p + fderiv ℂ (F i) p (Fin.tail w) := fun w i => by
    conv_rhs => rw [pi_eq_sum_univ' (Fin.tail w), map_sum]
    simp [mulVec, dotProduct, Fin.sum_univ_succ, mul_comm, Fin.tail]
  simp only [Ne, ← exists_mulVec_eq_zero_iff, not_exists, not_and, not_imp_not, funext_iff (f := pderivDivisibility F p *ᵥ _), this]
  exact ⟨fun H a v e => have := H (Fin.cons a v) e; ⟨congrFun this 0, funext fun i => congrFun this i.succ⟩,
    fun H w e => funext (Fin.cases (H _ _ e).1 (congrFun (H _ _ e).2))⟩

theorem FderivCondition.aInProof {F : κ → (Fin N → ℂ) → ℂ} {G p} (h : ∀ i, DifferentiableAt ℂ (F i) p) (g : DifferentiableAt ℂ G p)
    (g0Impl : G p ≠ 0) (n : FderivCondition (fun i v => F i v * G v) p) : FderivCondition F p := fun a v e => by
  obtain ⟨b, rfl⟩ := n (a - fderiv ℂ G p v / G p) v fun i => by
    rw [fderiv_fun_mul (h i) g]
    change _ + (F i p * fderiv ℂ G p v + G p * fderiv ℂ (F i) p v) = 0
    linear_combination G p * e i - F i p * div_mul_cancel₀ (fderiv ℂ G p v) g0Impl
  exact ⟨by simpa using b, rfl⟩

theorem tendstoGtFderiv {F : ℕ → (Fin N → ℂ) → ℂ} {G O p} (o : IsOpen O) (m : p ∈ O) (h : ∀ᶠ k in atTop, AnalyticOnNhd ℂ (F k) O)
    (t : TendstoUniformlyOn F G atTop O) (g : DifferentiableAt ℂ G p) (v) :
    Tendsto (fun k => fderiv ℂ (F k) p v) atTop (𝓝 (fderiv ℂ G p v)) := by
  have := ((t.comp fun s : ℂ => p + s • v).tendstoLocallyUniformlyOn.deriv (h.mono fun k a =>
    a.differentiableOn.comp (by fun_prop) fun _ b => b) (o.preimage (by fun_prop))).tendsto_at (a := 0) (by simpa using m)
  rw [← g.lineDeriv_eq_fderiv]
  exact this.congr' (h.mono fun k a => (a p m).differentiableAt.lineDeriv_eq_fderiv)

theorem arithmeticActionIdentity (γ δ : memPts N) (y) : arithmeticAction (γ * δ) y = arithmeticAction γ (arithmeticAction δ y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Int.castRingHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem arithmeticActionEqEval (y : MatrixMvPolynomialCondition N ℝ) : arithmeticAction 1 y = y :=
  (congrArg (· *ᵥ y) (Matrix.map_one _ Int.cast_zero Int.cast_one)).trans (one_mulVec y)
theorem arithmeticActionMembership (lv : F.CanonicalHeightsImpl) {γ y} (h : γ ∈ D.subMembership M) (hy : y ∈ D.X) : arithmeticAction γ y ∈ D.X :=
  (((lv D M).1 γ).1 h).1.2.subset ⟨y, hy, rfl⟩

theorem subringInProof_61 (lv : F.CanonicalHeightsImpl) (h : D.subringInProof_4 M k f) (e : ∀ y ∈ D.X, f' y = f y) : D.subringInProof_4 M k f' :=
  ⟨⟨h.1.1.imp fun _ a => ⟨a.1, fun y m => (e y m).trans (a.2 y m)⟩, h.1.2.imp fun _ a => a.imp fun _ a y m =>
    e y m ▸ a y m⟩, fun γ a y m => by rw [e y m, e _ (arithmeticActionMembership lv a m), h.2 γ a y m]⟩

theorem subringGtMul (s : SubalgebraCastGtCondition) (h : D.subringInProof_4 M k f) (h' : D.subringInProof_4 M k' f') : D.subringInProof_4 M (k + k') (f * f') :=
  ⟨(s D).1.elim fun _ a => (a _).1 (mul_mem ((a _).2 h.1) ((a _).2 h'.1)), fun γ a y m => by
    rw [Pi.mul_apply, Pi.mul_apply, h.2 γ a y m, h'.2 γ a y m, pow_add, mul_mul_mul_comm]⟩

theorem subringGtPow (s : SubalgebraCastGtCondition) (h : D.subringInProof_4 M k f) (n : ℕ) : D.subringInProof_4 M (n * k) (f ^ n) :=
  ⟨(s D).1.elim fun _ a => (a _).1 (_root_.pow_mem ((a _).2 h.1) n), fun γ a y m => by
    rw [Pi.pow_apply, Pi.pow_apply, h.2 γ a y m, mul_pow, pow_mul']⟩

theorem qParamIff (M0 : 0 < M) {m : ℕ} {z : Fin m → ℂ} (h : ∀ j, 0 ≤ (z j).im) :
    (fun j => ex (z j / (2 * M))) ∈ closedBall (0 : Fin m → ℂ) 1 :=
  mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    have := h j
    rw [ex, norm_exp, Real.exp_le_one_iff, show (2 * M : ℂ) = (2 * M : ℝ) by simp]
    simp [-ofReal_mul, div_ofReal_im]
    positivity)

theorem intermediateFieldGt (M0 : 0 < M) {m : ℕ} {η : ℝ} (h : 0 < η) :
    closedBall (0 : Fin m → ℂ) 1 ⊆ Metric.ball 0 (Real.exp (Real.pi * η / M)) :=
  closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity))

theorem matrixIsCompactSingleton (matrixInProof_30 : IsCompactIsOpenCondition) (M0 : 0 < M) (h : D.subringInProof_4 M k f) (h' : LinearIndependentEvalCondition D k' f') : LinearIndependentEvalCondition D (k + k') (f * f') := fun a x m j y t => by
  obtain ⟨η, hValuePos_3, O, -, o, -, H⟩ := matrixInProof_30 D M a {x} M0 isCompact_singleton (Set.singleton_subset_iff.2 m)
  obtain ⟨Θ, a1, a2, -⟩ := H k f h
  replace o := o ⟨x, rfl, rfl⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod isCompact_singleton).exists_bound_of_continuousOn
    (a1.continuousOn.mono (Set.prod_mono (intermediateFieldGt M0 hValuePos_3) (Set.singleton_subset_iff.2 o)))
  refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun s s0 => ?_) (by
    simpa using (h' a x m j y t).norm.const_mul C)
  have z : ∀ i, 0 ≤ ((Pi.single j (I * s) : _ → ℂ) i).im := fun i => by
    rw [Pi.single_apply]; split_ifs <;> simp [s0]
  rw [Pi.mul_apply, pow_add, mul_div_mul_comm, ← a2 x m o _ _ (fun i => (neg_lt_zero.2 hValuePos_3).trans_le (z i)) (t s s0),
    norm_mul, ← norm_pow, ← norm_div, mul_div_assoc, norm_mul, norm_div (_ ^ k)]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) (div_self_le_one _)).trans
    (hC _ ⟨qParamIff M0 z, rfl⟩)) (norm_nonneg _)

theorem yMemSubmodule : submoduleInProof_2 (⊤ : CoeffConstantZeroCondition N) = ⊤ := eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [isAdicCompleteIdeal, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)

theorem integralBoundEqTop : integralBound (⊤ : CoeffConstantZeroCondition N) = ⊤ := eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [comapIdentity, isAdicCompleteIdeal, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]⟩)

theorem inlEqMvPolynomial : D.SubSubmoduleCondition ⊤ D.y₀ := ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule.ge trivial⟩

theorem algOfRealEq : D.pm D.y₀ * D.pm D.y₀ = D.pm D.y₀ := by
  have h : D.ofRealIdentity_2 D.y₀ ^ 3 = -D.ofRealIdentity_2 D.y₀ := by
    rw [show D.ofRealIdentity_2 D.y₀ = ofRealHom.mapMatrix (ad D.L ℝ D.y₀) from Matrix.ext fun _ _ => by
      simp [Dt.ofRealIdentity_2, ad, comapIdentity, Matrix.sum_apply], ← map_pow, D.mem.1, map_neg]
  rw [Dt.pm, smul_mul_smul_comm, mul_sub, sub_mul, sub_mul, smul_mul_smul_comm, I_mul_I, smul_mul_assoc, mul_smul_comm,
    (pow_succ _ 2).symm.trans h, (pow_succ' _ 2).symm.trans h, ← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_succ _ 3, h,
    neg_mul, ← sq (D.ofRealIdentity_2 D.y₀)]
  module

theorem minpolyIdentityIdentity_3 (ch : PureShimura.N.EqvSymCondition) (addBound_3 : F.LieSubmoduleCondition) (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) : D.minpolyIdentity ⊤ D.y₀ = c.N := by
  obtain ⟨a, -, -, b⟩ := ((ch D).1 _ inlEqMvPolynomial.1).2 _ inlEqMvPolynomial.1
  rw [← (addBound_3 D _ _ inlEqMvPolynomial).2.2.2.2.2.2.1, ← Module.finrank_fin_fun ℂ (n := c.N),
    ← LinearMap.finrank_range_of_inj (f := c.B.mulVecLin) c.op.2.2.2.1]
  refine congrArg (fun U : Submodule ℂ _ => Module.finrank ℂ U) (le_antisymm (fun ξ h => ?_) ?_)
  · replace h : D.pm D.y₀ *ᵥ ξ = ξ := h.2.elim fun _ e => e ▸ (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) algOfRealEq)
    obtain ⟨t, ⟨y, m, e⟩, t0⟩ := (((tendsto_nhdsWithin_iff (f := fun t : ℂ => D.co D.y₀ D.y₀ + t • ξ)).2
      ⟨(Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)), .of_forall fun t => by
        rw [Set.mem_ofPred_eq, mulVec_add, mulVec_smul, a, h]⟩).eventually (b _ self_mem_nhdsWithin) |>.and
          self_mem_nhdsWithin).exists
    exact (Submodule.smul_mem_iff _ t0).1 (((LinearMap.range c.B.mulVecLin).add_mem_iff_right
      ⟨_, (c.bij.2 _ inlEqMvPolynomial.1).2.2⟩).1 ⟨_, (c.bij.2 y m).2.2.trans e⟩)
  · rintro _ ⟨v, rfl⟩
    have h : D.pm D.y₀ *ᵥ c.B *ᵥ v = c.B *ᵥ v := by rw [mulVec_mulVec, c.op.2.2.2.2]
    exact ⟨integralBoundEqTop.ge trivial, _, h⟩

theorem matrixNeZero (finsuppAntidiagIffDegree : MonodromyFramework.CharZeroCardCondition) (s : SubalgebraCastGtCondition) (psImpl : CastGtAtTopCondition) (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (M0 : 0 < M) (M3Impl : 3 ∣ M) {x} (m : x ∈ D.X) :
    ∀ᶠ k in atTop, ∃ E : Fin (c.N + 1) → MatrixMvPolynomialCondition D.n ℝ → ℂ, (∀ i, D.subringInProof_4 M k (E i) ∧ Bd D k (E i)) ∧
      FderivCondition (fun i v => E i (c.pt v)) (c.cd x) := by
  obtain ⟨𝓗, h1, -, h2, h3⟩ := finsuppAntidiagIffDegree D c
  obtain ⟨g, O, o, -, H⟩ := psImpl D M M0 M3Impl x m
  obtain ⟨x1, x2Impl, -⟩ := c.bij.2 x m
  let G : Fin (c.N + 1) → (Fin c.N → ℂ) → ℂ := Fin.cons 1 fun p v => v p
  choose E e1 e2 _ using fun i => H _ ((h1 (G i)).1 (i.cases (one_mem _) h2))
  obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := _root_.mem_nhds_iff.1 (inter_mem (c.op.1.mem_nhds x1) (tendsto_nhdsWithin_iff.2
    ⟨(c.analyticAtGtPolynomial.1 _ x1).continuousAt, mem_of_superset (c.op.1.mem_nhds x1) fun v a => (c.bij.1 v a).1⟩ (x2Impl.symm ▸ o)))
  have j := (h3 _).1 ((s D).2.1 g).1
  have t : ∀ i, TendstoUniformlyOn (fun k v => E i k (c.pt v) * D.castGt g (c.pt v) ^ k) (G i) atTop U := fun i =>
    (((e2 i).comp c.pt).mono fun v a => (u1 a).2).congr_right fun v a => congrArg (G i) (c.bij.1 v (u1 a).1).2
  have : Tendsto (fun k => pderivDivisibility (fun i v => E i k (c.pt v) * D.castGt g (c.pt v) ^ k) (c.cd x)) atTop (𝓝 (pderivDivisibility G (c.cd x))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (Fin.cases ((t i).tendsto_at wittVector) fun q => tendstoGtFderiv primrecGtUnpair wittVector ((e1 i).mono
      fun k a => (((h3 _).1 a.1.1.1).mul (j.pow k)).mono fun v a => (u1 a).1) (t i)
        (i.cases (differentiableAt_const _) fun p => differentiableAt_apply p _) _)
  filter_upwards [eventually_all.2 e1, ((continuous_id.matrix_det.tendsto _).comp this).eventually_ne (subDivisibility_3.2
    fun a v e => by
      obtain rfl : a = 0 := by simpa [G] using e 0
      exact ⟨rfl, funext fun p => by simpa [G, (hasFDerivAt_apply p _).fderiv] using e p.succ⟩),
    ((t 0).tendsto_at wittVector).eventually_ne one_ne_zero] with k a b n
  exact ⟨fun i => E i k, a, .aInProof (fun i => ((h3 _).1 (a i).1.1.1 _ x1).differentiableAt)
    ((j _ x1).pow k).differentiableAt (right_ne_zero_of_mul n) (subDivisibility_3.1 b)⟩

theorem finInf {P : ℕ → Prop} (h : ∀ᶠ k in atTop, P k) (mvPolynomialInProof : 0 < k) : ∀ᶠ j in atTop, P (k * j) :=
  (tendsto_id.const_mul_atTop' mvPolynomialInProof).eventually h

theorem varAtlas (ch : PureShimura.N.EqvSymCondition) (addBound_3 : F.LieSubmoduleCondition) (finsuppAntidiagIffDegree : MonodromyFramework.CharZeroCardCondition) (wo : MonodromyFramework.SubringMatrixCondition) (s : SubalgebraCastGtCondition) (psImpl : CastGtAtTopCondition) (matrixInProof_30 : IsCompactIsOpenCondition) (valuationLePow : ComputableUniformlyCondition) (a0 : SubmoduleSubmoduleMinpolyIdentity)
    (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (M0 : 0 < M) (M3Impl : 3 ∣ M) : ∃ (k : ℕ) (A : InsertRangeCondition D.X c.N), 0 < k ∧
      (∀ x : D.X, ∀ᶠ v in 𝓝 0, (A.φ x v).1 = c.pt (c.cd x + v)) ∧
      ∀ j φ, (φ ∈ A.R j ↔ ∃ f, D.subringInProof_4 M (k * j) f ∧ φ = fun x => f x.1) ∧ (φ ∈ A.J j → ∃ f,
        (∀ γ, ArithmeticActionCondition_2 D.L D.y₀ γ → LinearIndependentEvalCondition D (k * j) (idealInProof D γ (k * j) f)) ∧ φ = fun x => f x.1) := by
  classical
  have := a0 D M ⊤ _ M0 M3Impl inlEqMvPolynomial
  have ir := (addBound_3 D _ _ inlEqMvPolynomial).2.2.2.2.2.2.2.1
  rw [show D.submoduleSubmodule ⊤ D.y₀ = D.X from Set.ext fun y => and_iff_left (yMemSubmodule.ge trivial)] at this ir
  rw [minpolyIdentityIdentity_3 ch addBound_3 c] at this
  obtain ⟨k, A, mvPolynomialInProof, H⟩ := this
  obtain ⟨φ, ev⟩ : ∃ φ : D.X → (Fin c.N → ℂ) → D.X, ∀ x, ∀ᶠ v in 𝓝 0, (φ x v).1 = c.pt (c.cd x + v) :=
    ⟨fun x v => if h : c.cd x + v ∈ c.Ω then ⟨_, (c.bij.1 _ h).1⟩ else x, fun x => (((continuous_const_add _).tendsto' 0 _
      (add_zero _)).eventually (c.op.1.mem_nhds (c.bij.2 x x.2).1)).mono fun v h => congrArg Subtype.val (dif_pos h)⟩
  have analyticAtGtPolynomial : ∀ {w f} (x : D.X), D.subringInProof_4 M w f → AnalyticAt ℂ (fun v => f (c.pt v)) (c.cd x) := fun x h =>
    ((finsuppAntidiagIffDegree D c).choose_spec.2.2.2 _).1 h.1.1 _ (c.bij.2 x x.2).1
  have im : ∀ {w} {f : Fin (c.N + 1) → MatrixMvPolynomialCondition D.n ℝ → ℂ} (x : D.X), (∀ i, D.subringInProof_4 M w (f i)) →
      (AnalyticAtFderivCondition_2 (φ x) (fun i y => f i y.1) ↔ FderivCondition (fun i v => f i (c.pt v)) (c.cd x)) := fun x h =>
    uEqZero_6 (fun i => (analyticAtGtPolynomial x (h i)).differentiableAt) fun i => (ev x).mono fun _ => congrArg _
  refine ⟨k, ⟨A, φ, ⟨⟨_, inlEqMvPolynomial.1⟩⟩, fun i j => ⟨fun u h => (H j u).1.2 (((H j u).2.1 h).imp fun _ a => ⟨a.1, a.2.2⟩),
    fun u h => ?_⟩, fun x => ⟨Subtype.ext ((ev x).self_of_nhds.trans (by rw [add_zero, (c.bij.2 x x.2).2.1])),
      fun j u h => ?_⟩, fun x => ?_, fun j u h => ?_⟩, mvPolynomialInProof, ev, fun j u => ⟨(H j u).1, fun h =>
        ((H j u).2.1 h).imp fun _ a => a.2⟩⟩
  · obtain ⟨f, a, rfl⟩ := (H i u).1.1 h
    refine ⟨fun u h => ?_, fun u h => ?_⟩
    · obtain ⟨g, b, rfl⟩ := (H j u).1.1 h
      exact ⟨(H _ _).1.2 ⟨_, mul_add k i j ▸ subringGtMul s a b, rfl⟩, fun e => (ir f g a.1.1 b.1.1 fun y m =>
        congrFun e ⟨y, m⟩).imp (fun z => funext fun x => z x.1 x.2) fun z => funext fun x => z x.1 x.2⟩
    · obtain ⟨g, b, d, rfl⟩ := (H j u).2.1 h
      refine (H _ _).2.2 ⟨_, mul_add k i j ▸ subringGtMul s a b, fun γ t => ?_, rfl⟩
      rw [mul_add, show idealInProof D γ (k * i + k * j) (f * g) = idealInProof D γ (k * i) f * idealInProof D γ (k * j) g from funext fun y => by
        rw [Pi.mul_apply, idealInProof, idealInProof, idealInProof, pow_add, Pi.mul_apply, mul_div_mul_comm]]
      exact matrixIsCompactSingleton matrixInProof_30 M0 (((s D).2.2 γ _ f t).2.1 M a) (d γ t)
  · obtain ⟨f, a, rfl⟩ := (H j u).1.1 h
    exact ((analyticAtGtPolynomial x a).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)).congr
      ((ev x).mono fun _ e => congrArg f e.symm)
  · obtain ⟨j, ⟨E, a, n⟩, j0Impl⟩ := ((finInf (matrixNeZero finsuppAntidiagIffDegree s psImpl c M0 M3Impl x.2) mvPolynomialInProof).and (eventually_gt_atTop 0)).exists
    obtain ⟨i, b⟩ : ∃ i, E i x ≠ 0 := by
      by_contra! z
      exact one_ne_zero (n 1 0 fun i => by simp [(c.bij.2 x x.2).2.1, z]).1
    exact ⟨⟨j, _, (H j _).2.2 ⟨E i, (a i).1, fun γ t => valuationLePow D _ _ (mul_pos mvPolynomialInProof j0Impl) (((s D).2.2 γ _ _ t).2.2 (a i).2), rfl⟩,
      b⟩, j, _, j0Impl, fun i => (H j _).1.2 ⟨E i, (a i).1, rfl⟩, (im x fun i => (a i).1).2 n⟩
  · choose f a b using fun i => (H j _).1.1 (h i)
    obtain rfl := funext b
    refine ⟨_, _, (H _ _).1.2 ⟨_, subringGtPow s (wo D c M _ f a) k, rfl⟩, fun x => ?_⟩
    rw [im x a, ← subDivisibility_3, Pi.pow_apply, pow_ne_zero_iff mvPolynomialInProof.ne']
    simp only [pderivDivisibility, (c.bij.2 x x.2).2.1]

def CardLinearIndependentCondition : Prop := ∀ (D : Dt) (M m : ℕ), 0 < M → 3 ∣ M → 0 < m → ∃ (r : ℕ) (θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), ∃ 𝒯,
  ((∀ T ∈ 𝒯, T.card = 1) ∧ (LinearIndependent ℂ fun i (y : D.X) => θ y i) ∧ ∃ w, m ∣ w ∧ 0 < w ∧ ∀ j f, D.subringInProof_4 M (w * j) f ↔
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P) ∧ D.Base M θ 𝒯

theorem addBoundMvPolynomial_2 (ch : PureShimura.N.EqvSymCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (finsuppAntidiagIffDegree : MonodromyFramework.CharZeroCardCondition) (wo : MonodromyFramework.SubringMatrixCondition) (s : SubalgebraCastGtCondition) (psImpl : CastGtAtTopCondition)
    (matrixInProof_30 : IsCompactIsOpenCondition) (valuationLePow : ComputableUniformlyCondition) (a0 : SubmoduleSubmoduleMinpolyIdentity) (comapIffValuation : SubMembershipArithmeticAction) (fg : LinearIndependentMvPolynomial) : CardLinearIndependentCondition := fun D M μ M0 M3Impl valueNeZero_2 => by
  obtain ⟨c, -⟩ := addBound_2 D
  obtain ⟨k, A, mvPolynomialInProof, ev, H⟩ := varAtlas ch addBound_3 finsuppAntidiagIffDegree wo s psImpl matrixInProof_30 valuationLePow a0 c M0 M3Impl
  obtain ⟨e, r, θ, 𝒯, g0Impl, e0, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := fg _ _ A μ valueNeZero_2
  choose u u1 primrecGtUnpair using fun i => (H _ _).1.1 ((g1 1 fun x => θ x i).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ i, fun x =>
    (MvPolynomial.eval_X i).symm⟩)
  obtain rfl : θ = fun x i => u i x.1 := funext₂ fun x i => congrFun (primrecGtUnpair i) x
  rw [mul_one] at u1
  have finsuppStrictBound := mul_pos mvPolynomialInProof e0
  have primeInProof : ∀ j f, D.subringInProof_4 M (k * e * j) f ↔ ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧
      ∀ y ∈ D.X, f y = eval (fun i => u i y) P := fun j f => by
    rw [mul_assoc]
    exact ⟨fun h => ((g1 j _).1 ((H _ _).1.2 ⟨f, h, rfl⟩)).imp fun _ a => ⟨a.1, fun y m => a.2 ⟨y, m⟩⟩, fun ⟨P, a, b⟩ =>
      ((H _ _).1.1 ((g1 j fun x => f x.1).2 ⟨P, a, fun x => b x.1 x.2⟩)).elim fun _ h => subringInProof_61 lv h.1 fun y m =>
        congrFun h.2 ⟨y, m⟩⟩
  have par : ∀ {v : Fin r → ℂ} {t}, ∀ y ∈ D.X, (∀ i, v i * t = u i y) → t ≠ 0 ∧ (fun i => u i y) = t • v := fun y m h =>
    ⟨fun z => g2.ne ⟨y, m⟩ trivial (funext fun i => (h i).symm.trans (mul_eq_zero_of_right _ z)),
      funext fun i => (h i).symm.trans (mul_comm _ _)⟩
  have hs : ∀ {P : MvPolynomial (Fin r) ℂ} {j} (t : ℂ) v, P.IsHomogeneous j → eval (t • v) P = eval v P * t ^ j :=
    fun {P _} t v h => (congrArg (eval · P) (funext fun i => mul_comm _ _)).trans (mvPolynomialIdentity_19 v t h)
  have rangeMeasure : ∀ a : D.IsCompactIndLinearIndependentYData, ∃ Θ, a.Ext M (fun y i => u i y) 𝒯 Θ ∧ ∀ x ∈ a.K, ∀ z, (∀ j, 0 ≤ (z j).im) → ∃ y,
      D.subringInProof_7 (a.subringExt z) x y ∧ ∀ i, Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) i * D.castGt (D.e2 (a.subringExt z)) x ^ (k * e) = u i y :=
    fun a => by
      obtain ⟨η, hValuePos_3, O, oneMemPow, powBoundInProof, oneBound, T⟩ := matrixInProof_30 D M a _ M0 a.existsValuationSubringAlgebraMap.1 a.existsValuationSubringAlgebraMap.2
      choose Θ t1 t2 t3Impl using fun i => T _ _ (u1 i)
      have constantCoeffEqAdd := Set.prod_mono (intermediateFieldGt (m := a.m) M0 hValuePos_3) powBoundInProof
      refine ⟨fun p i => Θ i p, ⟨fun p m => analyticAt_pi_iff.2 fun i => t1 i p (constantCoeffEqAdd m), fun p m T t z => ?_, η, hValuePos_3,
        fun x m => ((((ch D).1 _ inlEqMvPolynomial.1).1 x (a.existsValuationSubringAlgebraMap.2 m)).eventually (oneMemPow.mem_nhds (powBoundInProof ⟨x, m, rfl⟩)) |>.and
          self_mem_nhdsWithin).mono fun x b z y p q => ⟨_, par y q.1 fun i => t2 i x b.2 b.1 z y p q⟩⟩, fun x m z p =>
        have p := fun j => (neg_lt_zero.2 hValuePos_3).trans_le (p j)
        (oneBound x (a.existsValuationSubringAlgebraMap.2 m) (powBoundInProof ⟨x, m, rfl⟩) z p).imp fun y q => ⟨q, fun i => t2 i x (a.existsValuationSubringAlgebraMap.2 m) (powBoundInProof ⟨x, m, rfl⟩) z y p q⟩⟩
      obtain ⟨i, rfl, b⟩ := continuousLinearMapInProof T t
      obtain ⟨f, f1, f2⟩ := (H _ _).2 b
      refine (Finset.prod_singleton _ _).trans (t3Impl i (fun a x m j y t => (f1 1 (((lv D M).1 1).1 (one_mem _)).1 a x m j y
        t).congr' ((eventually_ge_atTop 0).mono fun l analyticAtInProof => congrArg (· / _) ?_)) p (constantCoeffEqAdd m) z)
      obtain ⟨i', n⟩ := Function.ne_iff.1 (g2.ne ⟨_, (t l analyticAtInProof).1⟩ trivial)
      have := (u1 i').2 1 (one_mem _) _ (t l analyticAtInProof).1
      rw [arithmeticActionEqEval, eq_comm, mul_eq_right₀ n] at this
      rw [idealInProof, arithmeticActionEqEval, show D.castGt (adjoinEqA D 1) _ ^ _ = 1 from this, div_one]
      exact (congrFun f2 ⟨_, (t l analyticAtInProof).1⟩).symm
  refine ⟨r, fun y i => u i y, 𝒯, ⟨fun T t => (continuousLinearMapInProof T t).elim fun _ a => a.1 ▸ rfl, g0Impl.2, _, g0Impl.1.mul_left k, finsuppStrictBound, primeInProof⟩,
    fun i => (u1 i).1, ⟨_, finsuppStrictBound, primeInProof⟩, ⟨fun y m => g2.ne ⟨y, m⟩ trivial, fun y m =>
    g2.aevalIdentity_3 ⟨y, m⟩ trivial, fun z a b h => (g2.image z a b fun j P p q => h j P p fun y m => q ⟨y, m⟩ trivial).elim
      fun x a => ⟨x.1, x.2, a.2⟩⟩, fun y m y' m' => ⟨fun ⟨t, t0, p⟩ => by_contra fun n => ?_, ?_⟩, fun y ⟨a, b, _⟩ t h i => ?_,
    fun a => (rangeMeasure a).imp fun _ h => h.1, (comapIffValuation D M M0 M3Impl).imp fun 𝒞 h => ⟨h.1, h.2.1, fun a m => (rangeMeasure a).imp fun Θ b =>
      ⟨b.1, ?_⟩⟩⟩
  · obtain ⟨𝓜, o⟩ := (s D).1
    have key : ∀ y ∈ D.X, ∀ y' ∈ D.X, (∀ γ ∈ D.subMembership M, arithmeticAction γ y' ≠ y) → ∃ E : ℕ → MatrixMvPolynomialCondition D.n ℝ → ℂ,
        (∀ᶠ k in atTop, D.subringInProof_4 M k (E k)) ∧ Tendsto (fun k => ‖E k y‖ * cardEqT D y ^ k) atTop (𝓝 1) ∧
          Tendsto (fun k => ‖E k y'‖ ^ 2 * (cardEqT D y' * cardEqT D y) ^ k) atTop (𝓝 0) := fun y m y' m' n => by
      obtain ⟨g, O, a, b, T⟩ := psImpl D M M0 M3Impl y m
      obtain ⟨E, e1, e2, e3Impl⟩ := T 1 ((o 1).1 (one_mem _))
      exact ⟨E, e1.mono fun _ h => h.1, by simpa [b] using (e2.tendsto_at (mem_of_mem_nhdsWithin m a)).norm, e3Impl y' m' n⟩
    obtain ⟨E, e1, e2, e3Impl⟩ := key y m y' m' fun γ a b => n ⟨γ⁻¹, inv_mem a, by rw [← b, ← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval]⟩
    obtain ⟨E', d1, d2, d3⟩ := key y' m' y m fun γ a b => n ⟨γ, a, b.symm⟩
    obtain ⟨j, ⟨a, b⟩, l⟩ := (finInf ((e1.and d1).and ((e3Impl.mul d3).eventually_lt ((e2.mul d2).pow 2) (by simp))) finsuppStrictBound).exists
    obtain ⟨P, a1, a2⟩ := (primeInProof j _).1 a
    obtain ⟨Q, b1Impl, b2Impl⟩ := (primeInProof j _).1 b
    rw [a2 y m, a2 y' m', b2Impl y m, b2Impl y' m', show (fun i => u i y') = _ from p, hs _ _ a1, hs _ _ b1Impl, norm_mul,
      norm_mul] at l
    exact l.ne (by ring)
  · rintro ⟨γ, a, rfl⟩
    exact ⟨_, par _ m' fun i => (mul_comm _ _).trans ((u1 i).2 γ a y m).symm⟩
  · obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
    have n : ∀ᶠ t in 𝓝 0, y t ∈ D.X := mem_of_superset (ball_mem_nhds 0 one_pos) b
    have m := n.self_of_nhds
    obtain ⟨v, d⟩ : ∃ v, HasDerivAt (fun t => c.cd (y t)) v 0 := ⟨_, ((l.toContinuousLinearMap.differentiableAt.comp 0
      (differentiableAt_pi.2 fun i => (a i).differentiableAt (ball_mem_nhds 0 one_pos))).congr_of_eventuallyEq (n.mono
        fun t m => (LinearMap.congr_fun hl _).symm.trans (congrArg l (c.bij.2 _ m).2.2))).hasDerivAt⟩
    have analyticAtGtPolynomial := fun i => (((finsuppAntidiagIffDegree D c).choose_spec.2.2.2 _).1 (u1 i).1.1 _ (c.bij.2 _ m).1).differentiableAt
    obtain rfl := ((uEqZero_6 analyticAtGtPolynomial fun i => (ev ⟨_, m⟩).mono fun _ => congrArg (u i)).1 (subgroupInProof_2 ⟨_, m⟩) (-t) v fun i => by
      have := HasFDerivAt.comp_hasDerivAt (f := fun t => c.cd (y t)) 0 (analyticAtGtPolynomial i).hasFDerivAt d
      rw [← (this.congr_of_eventuallyEq (f₁ := fun t => u i (y t)) (n.mono fun t m =>
        congrArg (u i) (c.bij.2 _ m).2.1.symm)).deriv, h i, neg_mul]
      exact neg_add_eq_zero.2 (congrArg (t * u i ·) (c.bij.2 _ m).2.1)).2
    exact (hasDerivAt_pi.1 ((c.B.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq
      (f₁ := fun t => D.co D.y₀ (y t)) (n.mono fun t m => (c.bij.2 _ m).2.2.symm)) i).deriv.trans (by simp)
  · rintro ⟨q, _⟩ ⟨q1Impl, x, x1, rfl⟩ z
    obtain ⟨j, f, j0Impl, f1, ε, ε0, lo⟩ := h.2.2 a m
    obtain ⟨P, p1, p2⟩ := (primeInProof j _).1 (subringGtPow s f1 _)
    have := ContinuousWithinAt.closure_le (s := Set.univ.pi fun _ => closedBall 0 1 ∩ {0}ᶜ) (x := q)
      (f := fun _ => ε ^ (k * e)) (g := fun q => ‖eval (Θ (q, D.co D.y₀ x)) P‖) (mem_closure_pi.2 fun i _ => by
        obtain o | o := eq_or_ne (q i) 0
        · exact closure_mono (Set.inter_subset_inter_left _ ball_subset_closedBall) (isOpen_ball.inter_closure
            ⟨o ▸ mem_ball_self one_pos, dense_compl_singleton 0 _⟩)
        · exact subset_closure ⟨mem_closedBall_zero_iff.2 ((norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 q1Impl)), o⟩)
      continuousWithinAt_const ((MvPolynomial.continuous_eval P).continuousAt.comp (f := fun q => Θ (q, _)) ((b.1.1 _ ⟨q1Impl, x, x1,
        rfl⟩).continuousAt.comp (f := fun q => (q, D.co D.y₀ x)) (by fun_prop))).norm.continuousWithinAt fun q o => by
      have z : ∀ i, 0 ≤ (-I * (M / Real.pi : ℝ) * log (q i)).im := fun i => by
        simp only [neg_mul, mul_assoc, neg_im, I_mul_im, re_ofReal_mul, log_re, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos (norm_nonneg _)
          (mem_closedBall_zero_iff.1 (o i trivial).1))
      obtain ⟨y, y1Impl, y2⟩ := b.2 x x1 _ z
      rw [show (fun i => ex (-I * (M / Real.pi : ℝ) * log (q i) / (2 * M))) = q from funext fun i => by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
        have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        refine (congrArg exp ?_).trans (exp_log (o i trivial).2)
        push_cast
        field_simp
        rw [I_sq]
        ring] at y2
      obtain ⟨t0, t1⟩ := par y y1Impl.1 y2
      have := pow_le_pow_left₀ (by positivity) (lo x x1 _ y z y1Impl) (k * e)
      rw [← norm_pow (f y), show f y ^ _ = _ from p2 y y1Impl.1, t1, hs _ _ p1, mul_pow, pow_right_comm, norm_mul, norm_pow,
        ← norm_pow _ (k * e)] at this
      exact le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 t0) j)
    rw [z, ← zero_smul ℂ (0 : Fin r → ℂ), hs _ _ p1, zero_pow j0Impl.ne', mul_zero, norm_zero] at this
    exact this.not_gt (pow_pos ε0 _)

theorem algebraMapIdentity (h : CardLinearIndependentCondition) : SubringBaseCondition := fun D M M0 M3Impl => Exists₃.imp (fun _ _ _ => And.right) (h D M 1 M0 M3Impl one_pos)

end PureShimura.AutomorphicForms.IntermediateFieldAdjoinCondition
