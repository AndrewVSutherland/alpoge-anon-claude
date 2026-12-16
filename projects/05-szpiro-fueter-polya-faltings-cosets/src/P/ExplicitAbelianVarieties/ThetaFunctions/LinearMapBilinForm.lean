import P.ExplicitAbelianVarieties.ThetaFunctions.SuccNsmulFinsumMul
import P.ExplicitAbelianVarieties.ThetaFunctions.ExplicitBounds
import P.ExplicitAbelianVarieties.ThetaFunctions.ExistsRingAutAlgebraicClosure
import P.ExplicitAbelianVarieties.ThetaFunctions.TEqZero
import P.ExplicitAbelianVarieties.ThetaFunctions.CastRingHomToAddMonoidHom

section

open ExplicitBounds.MvPolynomialIdealCondition_2 ExplicitBounds.IsOpenInterPreimageIsOpenComplTheory
namespace ExplicitBounds.RingAutContinuousTheory

open Filter Topology Asymptotics Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}

noncomputable def explicitBounds_97 (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r →
    ℂ) (y : Fin 2 → ℂ)
    (b : ℂ) : ℂ :=
  (∏ i, τ i ^ (β (some i)).1) * b ^ (r * d - ∑ i, (β (some i)).1) *
    (y 1 ^ (β none).1 * y 0 ^ (d - β none))

theorem powIdentity_504 (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 →
    ℂ)
    (b c : ℂ) : explicitBounds_97 d β (b • τ) (c • y) b = b ^ (r * d) * c ^ d * explicitBounds_97 d β τ y
      1 := by
  obtain ⟨k, hk⟩ : ∃ k, r * d = ∑ i, (β (some i)).1 + k := Nat.exists_eq_add_of_le (by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ d fun i _ =>
      Nat.lt_succ_iff.1 (β (some i)).2)
  obtain ⟨l, hl⟩ : ∃ l, d = β none + l := Nat.exists_eq_add_of_le (by omega)
  simp only [explicitBounds_97, Pi.smul_apply, smul_eq_mul, hk, Nat.add_sub_cancel_left,
    Nat.sub_eq_of_eq_add' hl, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show c ^ d = c ^ (β none + l) from congrArg _ hl]
  ring

omit [FiniteDimensional ℂ E] in
theorem differentiableOnGtProd {V : Set E} {f : Fin r → E → ℂ} (s : Finset (Fin r))
    (h : ∀ i, DifferentiableOn ℂ (f i) V) : DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) V := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).fun_mul ih

omit [FiniteDimensional ℂ E] in
@[fun_prop]
theorem differentiableOnGt_10 {V : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 →
    ℂ} {b : E → ℂ} (d : ℕ)
    (β : Option (Fin r) → Fin (d + 1)) (hτ : DifferentiableOn ℂ τ V) (hy : DifferentiableOn ℂ y V)
    (hb : DifferentiableOn ℂ b V) :
      DifferentiableOn ℂ (fun z => explicitBounds_97 d β (τ z) (y z) (b z)) V :=
  ((differentiableOnGtProd _ fun i => (differentiableOn_pi.1 hτ i).pow _).mul
    (hb.pow _)).mul (((differentiableOn_pi.1 hy 1).pow _).mul ((differentiableOn_pi.1 hy 0).pow _))

variable {A D : Set E} {Λ : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ}

structure IdealMembershipIsOpenIsCompactData_2 (A D Λ : Set E) (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) : Prop where
  idealMembership_2 : IsOpen A
  existsValuationSubringAlgebraMap : IsCompact D
  differentiableOnInProof : DifferentiableOn ℂ τ A
  valueEqZero_14 : Differentiable ℂ y
  evalEqFderiv : ∀ z, ∃ l ∈ Λ, z - l ∈ D
  mapsToIdentity : ∀ l ∈ Λ, ∃ c : E → ℂ, Continuous c ∧ ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z ∧
    y (z + l) = c z • y z
  loc : ∀ x, ∃ (V : Set E) (b : E → ℂ) (p : E → Fin r → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z • τ z

noncomputable def explicitBounds_94 (τ : E → Fin r → ℂ) (y : E → Fin 2 →
    ℂ) (d : ℕ) (c : (Option (Fin r) → Fin (d + 1)) → ℂ) (z : E) : ℂ :=
  ∑ β, c β * explicitBounds_97 d β (τ z) (y z) 1

theorem IdealMembershipIsOpenIsCompactData_2.isCompactLeNorm (h : IdealMembershipIsOpenIsCompactData_2 A D Λ τ y) :
    ∃ K, IsCompact K ∧ K ⊆ A ∧ ∀ z ∈ A, ∃ N ∈ 𝓝 z, ∃ C : ℝ,
    ∀ d c, ∀ z ∈ N, ∃ w ∈ K,
      ‖explicitBounds_94 τ y d c z‖ ≤ C ^ d * ‖explicitBounds_94 τ y d c w‖ := by
  choose V b p Vleft Vright b1Impl p1 b2Impl b3Impl using h.loc
  choose K N K1 submoduleMatrix K2 subgroupInProof_7 using fun x => normBoundInProof_63 (Vleft x) (Vright x) (b1Impl x)
    (b2Impl x x (Vright x))
  obtain ⟨T, -, hT⟩ := h.existsValuationSubringAlgebraMap.elim_nhds_subcover (fun x => interior (N x) ∩ V x) fun x _ =>
    inter_mem (interior_mem_nhds.2 (submoduleMatrix x)) ((Vleft x).mem_nhds (Vright x))
  refine ⟨⋃ x ∈ T, K x, T.isCompact_biUnion fun x _ => K1 x, Set.iUnion₂_subset fun x _ w hw =>
    (b3Impl x w (K2 x w hw).1 (K2 x w hw).2).1, fun z hz => ?_⟩
  obtain ⟨l, l1, l2Impl⟩ := h.evalEqFderiv z
  obtain ⟨γ, gcdInProof_2, gcdInProof_3⟩ := h.mapsToIdentity l l1
  obtain ⟨x, x1, x2Impl⟩ := Set.mem_iUnion₂.1 (hT l2Impl)
  obtain ⟨K', N', k1Impl, n1, k2Impl, k3⟩ :=
    normBoundInProof_63 ((isOpen_interior.inter (Vleft x)).inter h.idealMembership_2)
    ⟨x2Impl, (gcdInProof_3 _).1.1 (by simpa using hz)⟩ ((b1Impl x).mono fun _ h => h.1.2) (b2Impl x _ x2Impl.2)
  obtain ⟨M, hM⟩ := (K1 x).exists_bound_of_continuousOn
    ((b1Impl x).continuousOn.mono fun w hw => (K2 x w hw).1)
  obtain ⟨M', hM'⟩ := k1Impl.exists_bound_of_continuousOn (((b1Impl x).continuousOn.mono
    fun w hw => (k2Impl w hw).1.1.2).inv₀ fun w hw => (k2Impl w hw).2)
  have t : Tendsto (· - l) (𝓝 z) (𝓝 (z - l)) := (continuous_sub_right l).tendsto z
  refine ⟨_, t (inter_mem n1 (gcdInProof_2.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))),
    (‖γ (z - l)‖ + 1) * (M' * M) ^ r, fun d c z' hz' => ?_⟩
  have differentiableOnInProof := h.differentiableOnInProof
  have dp := p1 x
  have valueEqZero_14 := h.valueEqZero_14
  have dbImpl := b1Impl x
  obtain ⟨w, w1Impl, w2Impl⟩ := k3 (explicitBounds_94 τ y d c) (DifferentiableOn.mono (by
    unfold explicitBounds_94
    fun_prop) Set.inter_subset_right) _ hz'.1
  obtain ⟨w', submoduleExpSym, submoduleInProof_20⟩ := subgroupInProof_7 x (fun z => ∑ β, c β * explicitBounds_97 d β (p x z) (y z) (b x z)) (by
    fun_prop) w (interior_subset (k2Impl w w1Impl).1.1.1)
  have e : ∀ w ∈ V x, b x w ≠ 0 → ∑ β, c β * explicitBounds_97 d β (p x w) (y w) (b x w) =
      b x w ^ (r * d) * explicitBounds_94 τ y d c w := fun w a a' => by
    rw [(b3Impl x w a a').2, explicitBounds_94, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := powIdentity_504 d β (τ w) (y w) (b x w) 1
    rw [one_smul] at this
    rw [this]
    ring
  have e' : explicitBounds_94 τ y d c z' = γ (z' - l) ^ d * explicitBounds_94 τ y d c (z' - l) := by
    rw [explicitBounds_94, explicitBounds_94, Finset.mul_sum, ← sub_add_cancel z' l, (gcdInProof_3 _).2.1,
      (gcdInProof_3 _).2.2, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := powIdentity_504 d β (τ (z' - l)) (y (z' - l)) 1 (γ (z' - l))
    rw [one_smul] at this
    rw [this]
    ring
  refine ⟨w', Set.mem_biUnion x1 submoduleExpSym, ?_⟩
  rw [e w (k2Impl w w1Impl).1.1.2 (k2Impl w w1Impl).2, e w' (K2 x w' submoduleExpSym).1 (K2 x w' submoduleExpSym).2, norm_mul, norm_mul,
    norm_pow, norm_pow, ← le_inv_mul_iff₀ (pow_pos (norm_pos_iff.2 (k2Impl w w1Impl).2) _), ← inv_pow,
    ← norm_inv] at submoduleInProof_20
  have a1 := hM w' submoduleExpSym
  have a2 : ‖(b x w)⁻¹‖ ≤ M' := hM' w w1Impl
  have a3 : ‖γ (z' - l)‖ ≤ ‖γ (z - l)‖ + 1 := le_of_lt hz'.2
  have a4Impl := (norm_nonneg _).trans a2
  rw [e', norm_mul, norm_pow, mul_pow, ← pow_mul, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul (by gcongr) (w2Impl.trans (submoduleInProof_20.trans (by gcongr))) (norm_nonneg _) (by positivity)

theorem IdealMembershipIsOpenIsCompactData_2.normEqZero_2 (h : IdealMembershipIsOpenIsCompactData_2 A D Λ τ y) :
    ∃ (S : Finset E) (L : ℕ), ↑S ⊆ A ∧ ∀ d c,
    (∀ a ∈ S, (fun w => explicitBounds_94 τ y d c (a + w)) =O[𝓝 0] fun w => ‖w‖ ^ (L * d + 1)) →
      ∀ z ∈ A, explicitBounds_94 τ y d c z = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, k1Impl, k2Impl, k3⟩ := h.isCompactLeNorm
  obtain ⟨δ, δ0, hδ⟩ := k1Impl.exists_cthickening_subset_open h.idealMembership_2 k2Impl
  obtain ⟨S, a1, a2, a3⟩ := k1Impl.finite_cover_balls (half_pos δ0)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ d c, ∀ z ∈ cthickening δ K, ∃ w ∈ K,
      ‖explicitBounds_94 τ y d c z‖ ≤ 2 ^ (L * d) * ‖explicitBounds_94 τ y d c w‖ := by
    choose! N submoduleMatrix C hC using k3
    obtain ⟨T, t1, t2⟩ := (k1Impl.cthickening (r := δ)).elim_nhds_subcover N fun x hx => submoduleMatrix x (hδ hx)
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (∑ x ∈ T, |C x|) (one_lt_two (α := ℝ))
    refine ⟨L, fun d c z hz => ?_⟩
    obtain ⟨x, x1, x2Impl⟩ := Set.mem_iUnion₂.1 (t2 hz)
    refine (hC x (hδ (t1 x x1)) d c z x2Impl).imp fun w hw => ⟨hw.1, hw.2.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))⟩
    rw [abs_pow, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.single_le_sum (f := fun x => |C x|)
      (fun _ _ => abs_nonneg _) x1).trans hL.le) d
  refine ⟨a2.toFinset, L, by simpa using a1.trans k2Impl, fun d c hH u hu => ?_⟩
  obtain ⟨N, n1, C, hC⟩ := k3 u hu
  obtain ⟨k, hk, e⟩ := hC d c u (mem_of_mem_nhds n1)
  have differentiableOnGtEval : DifferentiableOn ℂ (explicitBounds_94 τ y d c) A := by
    have differentiableOnInProof := h.differentiableOnInProof
    have valueEqZero_14 := h.valueEqZero_14
    unfold explicitBounds_94
    fun_prop
  replace hL := hL d c
  clear hC
  generalize explicitBounds_94 τ y d c = g at *
  generalize L * d = n at *
  obtain ⟨z, z1Impl, z2Impl⟩ := k1Impl.exists_isMaxOn ⟨k, hk⟩ (differentiableOnGtEval.continuousOn.mono k2Impl).norm
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (a3 z1Impl)
  have sub : ball a δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (a1 ha) δ)
  have H' : g =O[𝓝 a] fun w => ‖w - a‖ ^ (n + 1) := by
    have := (hH a (a2.mem_toFinset.2 ha)).comp_tendsto
      (k := fun w => w - a) (l' := 𝓝 a) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have g0Impl : g a = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := g)
    (R₂ := 2 ^ n * ‖g z‖) (n := n) (differentiableOnGtEval.mono (sub.trans hδ))
    (fun w hw => by
      obtain ⟨k, hk, e⟩ := hL w (sub hw)
      rw [g0Impl, mem_closedBall_zero_iff]
      exact e.trans (mul_le_mul_of_nonneg_left (z2Impl hk) (by positivity)))
    (by
      simp only [g0Impl, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow n.lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (ball_subset_ball (half_le_self δ0.le) hz)
  have d' : dist z a / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ δ0]
    linarith [mem_ball.1 hz]
  rw [g0Impl, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d' _)
    (by positivity))
  rw [pow_succ, mul_right_comm, ← mul_assoc, ← mul_pow] at S
  norm_num at S
  have : ‖g k‖ ≤ ‖g z‖ := z2Impl hk
  rw [norm_le_zero_iff.1 (by linarith : ‖g k‖ ≤ 0), norm_zero, mul_zero] at e
  exact norm_le_zero_iff.1 e

theorem IdealMembershipIsOpenIsCompactData_2.qNeEval_2 (h : IdealMembershipIsOpenIsCompactData_2 A D Λ τ y)
    (h2 : Module.finrank ℂ E = r) :
    ∃ Q : MvPolynomial (Option (Fin r)) ℂ, Q ≠ 0 ∧ ∀ z ∈ A, y z 0 ≠ 0 →
      eval (fun o => o.elim (y z 1 / y z 0) (τ z)) Q = 0 := by
  classical
  obtain ⟨S, L, hS, hH⟩ := h.normEqZero_2
  obtain ⟨k, hk⟩ : ∃ k, S.card * (L + 1) ^ r = k := ⟨_, rfl⟩
  choose B hB using fun a : S => sumEqNorm (fun β x =>
    explicitBounds_97 k β (τ x) (y x) 1) (a := a)
    (fun β => analyticOnNhdInProof_8 h.idealMembership_2 (by
      have differentiableOnInProof := h.differentiableOnInProof
      have valueEqZero_14 := h.valueEqZero_14
      fun_prop) _ (hS a.2)) (L * k + 1)
  let T : Matrix (S × (Fin (Module.finrank ℂ E) → Fin (L * k + 1))) (Option (Fin r) →
    Fin (k + 1)) ℂ :=
    fun x β => B x.1 x.2 β
  obtain ⟨c, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun, h2, Fintype.card_option]
      calc _ ≤ S.card * ((L + 1) * (k + 1)) ^ r := by
            gcongr
            nlinarith [Nat.zero_le L, Nat.zero_le k]
        _ = k * (k + 1) ^ r := by rw [mul_pow, ← mul_assoc, hk]
        _ < _ := by
            rw [pow_succ' _ r]
            exact Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  let e : (Option (Fin r) → Fin (k + 1)) → Option (Fin r) →₀ ℕ :=
    fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have condInr : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu y0Impl => ?_⟩
  · simpa [coeff_sum, coeff_monomial, condInr.eq_iff] using congrArg (fun q : MvPolynomial _ _ =>
      q.coeff (e β)) z
  have := hH k c (fun a ha => hB ⟨a, ha⟩ c fun α => (Finset.sum_congr rfl fun β _ =>
    mul_comm _ _).trans
    (congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, α))) u hu
  refine mul_left_cancel₀ (pow_ne_zero k y0Impl) ?_
  rw [mul_zero, ← this, explicitBounds_94, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [eval_monomial, Finsupp.prod_fintype, e, explicitBounds_97, pow_zero, implies_true,
    Fintype.prod_option,
    Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim, one_pow,
    div_pow, pow_sub₀ _ y0Impl (Nat.lt_succ_iff.1 (β none).2)]
  field_simp

end ExplicitBounds.RingAutContinuousTheory

end

section

open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitBounds.RingAutContinuousTheory

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldAlgebraicClosure_2} {e : algebraicClosureInProof →+* ℂ} {B : IrredInlCondition M}
    {w : B.X ⟶ B.X}
  {j : FinInProof (Fin g) →+ AdditiveOverSpecCarrier_2 B (e.comp (algebraMap M algebraicClosureInProof))} {σ : RingAut ℂ}

theorem addSubgroupIff_4 {x : FinInProof (Fin g)} :
    x ∈ addSubgroupInProof_14 g ↔ ∃ l, x = explicitBounds_2 l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [explicitBounds_2]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [explicitBounds_2]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [explicitBounds_2]⟩

def addMonoidHomMk_2 (g : ℕ) : ExplicitBoundsCarrier (Fin g) →+ FinInProof (Fin g) :=
  AddMonoidHom.mk' explicitBounds_6 fun a b => by ext <;> simp [explicitBounds_6]

theorem addSubgroupIffSubmodule_3 {n : ℕ} {a : ExplicitBoundsCarrier (Fin g)} :
    n • explicitBounds_6 a ∈ addSubgroupInProof_14 g ↔ n • a ∈ submoduleInProof_55 _ := by
  rw [submoduleIff_10, ← addSubgroupIff_4]
  exact iff_of_eq (congrArg _ (map_nsmul (addMonoidHomMk_2 g) n a).symm)

theorem addSubgroupIffSubmodule_4 {a : ExplicitBoundsCarrier (Fin g)} :
    explicitBounds_6 a ∈ addSubgroupInProof_14 g ↔ a ∈ submoduleInProof_55 _ := by
      simpa using addSubgroupIffSubmodule_3 (n := 1)

theorem xIdentity_52 {n : ℕ} (hn : n ≠ 0) {x : FinInProof (Fin g)}
    (h : n • x ∈ addSubgroupInProof_14 g) : ∃ a, explicitBounds_6 a = x := by
  obtain ⟨l, hl⟩ := addSubgroupIff_4.1 h
  exact xIdentity_11 ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem submoduleMembership_43 {U : FinInProof (Fin g) →ₗ[ℝ] FinInProof
    (Fin g)} (h : ∀ l ∈ addSubgroupInProof_14 g, U l ∈ addSubgroupInProof_14 g) :
    ∃ U' : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g),
      (∀ a, explicitBounds_6 (U' a) = U (explicitBounds_6 a)) ∧ ∀ l ∈ submoduleInProof_55 _,
      U' l ∈ submoduleInProof_55 _ := by
  choose f hf using fun a : ExplicitBoundsCarrier (Fin g) => show ∃ b, addMonoidHomMk_2 g b = U (addMonoidHomMk_2 g a) by
    obtain ⟨m, m0, hm⟩ := mNeSubmodule a
    exact xIdentity_52 m0 (map_nsmul U m _ ▸ h _
      (addSubgroupIffSubmodule_3.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => injectiveInProof_47 (show addMonoidHomMk_2 g _ = addMonoidHomMk_2 g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => addSubgroupIffSubmodule_4.1 ?_⟩
  exact (congrArg (· ∈ addSubgroupInProof_14 g) (hf l)).mpr (h _ (addSubgroupIffSubmodule_4.2 hl))

theorem castSmulEqNsmulSmulInvSmulEq (h : IsSymmPosDefCondition Ω) {n : ℕ} (hn : n ≠ 0)
    {U : ExplicitBoundsCarrier (Fin g) →ₗ[ℚ] ExplicitBoundsCarrier (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ submoduleInProof_55 _ → U a - a ∈ submoduleInProof_55 _)
      {a : ExplicitBoundsCarrier (Fin g)} (ha : n • a ∈ submoduleInProof_55 _) :
    expInProof_6 Ω (explicitBounds_6 (U a)) = expInProof_6 Ω (explicitBounds_6 a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := existsIffSubmoduleDotProduct ha hμ
  have := (expGt_2 h one_ne_zero).mapsToIdentity ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + explicitBounds_7 a ((2 * n) • l) = 2 *
    (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [explicitBounds_7, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, expIdentity_9 (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), expEqOne, one_mul]

end ExplicitBounds.RingAutContinuousTheory

end

section

section
open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitBounds.RingAutContinuousTheory

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldAlgebraicClosure_2} {e : algebraicClosureInProof →+* ℂ} {B : IrredInlCondition M}
    {w : B.X ⟶ B.X}
  {j : FinInProof (Fin g) →+ AdditiveOverSpecCarrier_2 B (e.comp (algebraMap M algebraicClosureInProof))} {σ : RingAut ℂ}
section
variable {τ : RingAut ℂ} {a a' a'' b b' : FinInProof (Fin g)} {n : ℕ}

theorem addSubgroupIff_12 : a ∈ addSubgroupInProof_14 g ↔ ∃ l, explicitBounds_2 l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' explicitBounds_2 fun _ _ =>
    addIdentity_14 _ _).range.closure_eq a :)

noncomputable def basisFunProd (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem addSubgroupMembership_7 (i) : basisFunProd g i ∈ addSubgroupInProof_14 g := by
  rcases i with i | i
  · exact addSubgroupIff_12.2 ⟨(Pi.single i 1, 0), by
      rw [singleIdentity_63]; ext j <;> simp [basisFunProd]⟩
  · exact addSubgroupIff_12.2 ⟨(0, Pi.single i 1), by
      rw [singleIdentity_92]; ext j <;> simp [basisFunProd]⟩

theorem addSubgroupLeG {G : AddSubgroup (FinInProof (Fin g))} (h : ∀ i,
    basisFunProd g i ∈ G) : addSubgroupInProof_14 g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := addSubgroupIff_12.1 ha
  rw [← (basisFunProd g).sum_repr (explicitBounds_2 l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [basisFunProd, explicitBounds_2, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [basisFunProd, explicitBounds_2, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem specConditionIff (hσ : ∀ z ∈ M, σ (e z) = e z) :
    SpecCondition_2 j σ a a' ↔ AdditiveOverSpecCarrier_2.toFunAdditive B _ (algebraMapIdentity_74 hσ) (j a) = j a' :=
  ⟨fun k => AdditiveOverSpecCarrier_2.ext k, fun k => congrArg AdditiveOverSpecCarrier_2.specInProof_2 k⟩

noncomputable def linearMapBilinForm (g : ℕ) : LinearMap.BilinForm ℝ (FinInProof (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * explicitBounds a b) (fun _ _ _ => by
    rw [explicitBoundsIdentity_3, mul_add])
    (fun _ _ _ => by rw [explicitBoundsIdentity, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [explicitBoundsIdentity_5, mul_add])
    fun _ _ _ => by rw [explicitBoundsIdentity_2, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (FinInProof (Fin g))}

theorem aIdentity_39 {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • basisFunProd g i) (m • basisFunProd g i') = A' (m • basisFunProd g i)
      (m • basisFunProd g i')) : A = A' :=
  LinearMap.ext_basis (basisFunProd g) (basisFunProd g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end

end ExplicitBounds.RingAutContinuousTheory

end

section
open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.GroundNumberFieldCondition ExplicitBounds.ThetaFunctions
namespace ExplicitBounds.RingAutContinuousTheory

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldAlgebraicClosure_2} {e : algebraicClosureInProof →+* ℂ} {B : IrredInlCondition M}
    {w : B.X ⟶ B.X}
  {j : FinInProof (Fin g) →+ AdditiveOverSpecCarrier_2 B (e.comp (algebraMap M algebraicClosureInProof))} {σ : RingAut ℂ}

theorem aIdentity_179 {a : FinInProof (Fin g)} (h : a ∈ addSubgroupInProof_14 g) :
    ∃ l, explicitBounds_2 l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, valueEqZero_64⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, addIdentity_14 l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [explicitBounds_2]⟩

theorem addSubgroupToLinearEquiv (A : FinInProof (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    DiscreteTopologySubmoduleCondition ((addSubgroupInProof_14 g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := aIdentity_179 ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i =>
        k _ (((norm_le_pi_norm (explicitBounds_2 l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i =>
        k _ (((norm_le_pi_norm (explicitBounds_2 l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, pairIdentity, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := nEqZero_2 (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact pairIdentity (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem continuousIdentity_8 (h : IsSymmPosDefCondition Ω) {l : FinInProof (Fin g)}
    (hl : l ∈ addSubgroupInProof_14 g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, expInProof_24 4 Ω (z + explicitBounds_3 Ω l) = c z • expInProof_24 4 Ω z := by
  obtain ⟨l, rfl⟩ := aIdentity_179 hl
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  refine ⟨fun z =>
    (expInProof_3 (((4 : ℕ) : ℂ) ^ 2 * (explicitBounds_5 (P.symm z + explicitBounds_2 l).1 ⬝ᵥ P
      (P.symm z + explicitBounds_2 l))))⁻¹ *
    (expInProof_3 (((4 : ℕ) : ℂ) ^ 2 * explicitBounds (P.symm z) (explicitBounds_2 l)) *
      expInProof_3 (((4 : ℕ) : ℂ) ^ 2 * (explicitBounds_5 (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := differentiableExp.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => expNeZero _) ?_ <;>
      simp only [explicitBounds, explicitBounds_5, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.subalgebraOpensEqExp_2 (m := 4) (by decide) a l
    rw [h.subalgebraOpensEqExp,
      h.subalgebraOpensEqExp, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (expNeZero _)]

theorem lawMvPolynomialGt_2 {T J : Type} [AddCommGroup T] {x : T → J →
    ℂ} (h : LawMvPolynomialIsWeightedData_2 2 x) (σ : RingAut ℂ) :
    LawMvPolynomialIsWeightedData_2 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end ExplicitBounds.RingAutContinuousTheory

end

end
