import P.PureShimuraVarieties.GaloisActionOnPoints.BijVectorField

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory
open Matrix Complex Filter Topology SmulRightLFderivNegTheory
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition SubfieldCountableCondition EqvSymCondition)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (mulAssocMulNonsingInvCancelLeft mulEqLie)
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum chartImpl E SubgroupEquivSubmoduleCondition chartMulIdentity interIdentity)
variable {D : Dt} {y y' : MatrixMvPolynomialCondition D.n ℝ} {f f' f'' g g' : DerivationMatrixCondition D} {k l : ℕ} (K : HasDerivAtCondition D) (c : numberFieldHeight D)

theorem traceLeCard {κ : Type} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ} (h : A * A = A) :
    ∃ m : ℕ, A.trace = m ∧ (m = 0 → A = 0) := by
  have p : LinearMap.IsProj (LinearMap.range (toLin' A)) (toLin' A) := ⟨fun x => LinearMap.mem_range_self _ x, by
    rintro _ ⟨x, rfl⟩
    rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  exact ⟨_, (trace_toLin'_eq A).symm.trans p.trace, fun z =>
    toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z))⟩
theorem hom {κ : Type} {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (t : ℂ) (v : κ → ℂ) :
    t ^ j * MvPolynomial.eval v P = MvPolynomial.eval (fun i => t * v i) P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = j := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (MvPolynomial.mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem aevalEquivEqMinpoly {a b d : Type} [Fintype b] (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) (B : Matrix b d ℂ) :
    (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul
theorem matrixEqOne_31 {a : Type} [DecidableEq a] (σ : ℂ ≃+* ℂ) : (1 : Matrix a a ℂ).map σ = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem isSmoothForm {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) : (A.map σ.symm).map σ = A :=
  Matrix.ext fun _ _ => σ.apply_symm_apply _
theorem fEqInProof (σ : ℂ ≃+* ℂ) (G : FlipCondition D.n ℂ) (v : MatrixMvPolynomialCondition D.n ℂ) : σ ∘ (G *ᵥ v) = G.map σ *ᵥ (σ ∘ v) :=
  (ringHomMapMulVecEq (σ : ℂ →+* ℂ) G v).symm

def jjImpl (w : List (ℂ × MatrixMvPolynomialCondition D.n ℂ)) (k : ℕ) (f : DerivationMatrixCondition D) (y : MatrixMvPolynomialCondition D.n ℝ) : ℂ := jt K.V w (K.hat k f) (1, K.cd y)
theorem nilConsEq_4 {F : ℂ × (Fin K.N → ℂ) → ℂ} {p} (h : AnalyticAt ℂ F p) (a : ℂ) (w) : jt K.V w (a • F) =ᶠ[𝓝 p] a • jt K.V w F := by
  induction w with
  | nil => rfl
  | cons x w ih => exact (fderivMonoEq ih).trans ((analyticAtInProof_11 (analyticAtInProof_12 K) h w).eventually_analyticAt.mono fun q b =>
      DFunLike.congr_fun (fderiv_const_smul b.differentiableAt a) _)
theorem mulLeftCommAnalyticAtEq (a : ℂ) : K.hat k (a • f) = a • K.hat k f := funext fun _ => mul_left_comm _ _ _
theorem mulIdentity_1028 (hy : y ∈ D.X) (h : AnalyticAtCondition_2 D f y) (a : ℂ) (w) : jjImpl K w k (a • f) y = a * jjImpl K w k f y := by
  rw [jjImpl, mulLeftCommAnalyticAtEq]; exact (nilConsEq_4 K (analyticAtInProof_3 K hy h 1) a w).eq_of_nhds
theorem constSmul_2 (h : AnalyticAtCondition_2 D f y) (a : ℂ) : AnalyticAtCondition_2 D (a • f) y :=
  let ⟨_, p, q⟩ := h
  ⟨_, (analyticAt_const (v := a)).mul p, q.mono fun _ e => congrArg (a * ·) e⟩
theorem evalIff (hy : y ∈ D.X) (h : AnalyticAtCondition_2 D f y) (s : ℂ) (w) : jt K.V w (K.hat k f) (s, K.cd y) = s ^ k * jjImpl K w k f y := by
  let Φ := (s • ContinuousLinearMap.fst ℂ ℂ (Fin K.N → ℂ)).prod (ContinuousLinearMap.snd ℂ ℂ (Fin K.N → ℂ))
  have := (pull (τ := id) (p := (1, K.cd y)) (p' := (s, K.cd y)) (analyticAtInProof_12 K) (Φ.analyticAt _) (Prod.ext (mul_one s) rfl) (fun x => .of_forall fun q =>
    (DFunLike.congr_fun Φ.fderiv _).trans (Prod.ext (mul_assoc _ _ _).symm rfl)) (analyticAtInProof_3 K (k := k) hy h s)).2.2 w
  rw [List.map_id, show K.hat k f ∘ Φ = K.hat k (s ^ k • f) from funext fun q =>
    (congrArg (· * _) ((mul_pow s q.1 k).trans (mul_comm _ _))).trans (mul_assoc _ _ _)] at this
  exact this.symm.trans (mulIdentity_1028 K hy h _ w)
theorem powIff_67 : K.J c k f f' ↔ AnalyticAtCondition_2 D f c.y ∧ AnalyticAtCondition_2 D f' c.y' ∧
    ∀ w, c.σ (jjImpl K w k f c.y) = c.s ^ k * jjImpl K (w.map c.τ) k f' c.y' :=
  ⟨fun h => have b := analyticAtConstCompOfEq K c.ok.2.1 c.ok.2.2.2.1 h.2.1
    ⟨analyticAtConstCompOfEq K c.ok.1 one_ne_zero h.1, b, fun w => (h.2.2 w).trans (evalIff K c.ok.2.1 b _ _)⟩,
  fun ⟨a, b, h⟩ => ⟨analyticAtInProof_3 K c.ok.1 a _, analyticAtInProof_3 K c.ok.2.1 b _, fun w => (h w).trans (evalIff K c.ok.2.1 b _ _).symm⟩⟩
theorem tendstoContinuousAtSndEq (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) (s : ℂ) : K.hat k f =ᶠ[𝓝 (s, K.cd y)] K.hat k g :=
  (((tendstoInProof_6 K hy).comp (continuousAt_snd (p := (s, K.cd y))).tendsto).eventually e).mono fun q a => congrArg (q.1 ^ k * ·) a
theorem ring : ∃ S : Subring _, (∀ F F', (F, F') ∈ S ↔ K.G c F F') ∧ ∀ a, ((fun _ => a), fun _ => c.σ a) ∈ S :=
  ⟨_, fun F F' => ⟨const (analyticAtInProof_12 K) 0 (F, F'), fun h => Subring.subset_closure (Or.inr h)⟩, fun a =>
    Subring.subset_closure (Or.inr (const (analyticAtInProof_12 K) a _ (Subring.subset_closure (Or.inl rfl))))⟩
theorem fIff_2 (s : Function.Surjective c.τ) (h : K.J c k f f') : K.J c k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'' := by
  refine ⟨fun h' => ?_, fun e => AnalyticAtFilterCondition.congr h .rfl (tendstoContinuousAtSndEq K c.ok.2.1 e _)⟩
  obtain ⟨S, m, -⟩ := ring K c
  have z := AnalyticAtFilterCondition.aevalIff (analyticAtInProof_12 K) ((m _ _).1 (sub_mem ((m _ _).2 h) ((m _ _).2 h'))) (fun q => (s (q.1 / c.s, K.B *ᵥ q.2)).imp
    fun x e => (congrArg (K.V · _) e).trans ((mulIdentity_237 K _ _ _).trans (Prod.ext (mul_div_cancel₀ _ c.ok.2.2.2.1) rfl)))
    (.of_eq (sub_self _))
  filter_upwards [(tendsto_const_nhds.prodMk_nhds (K.analyticAtGtPolynomial.2 _ c.ok.2.1)).eventually z, self_mem_nhdsWithin] with x e hx
  have e : c.s ^ k * f' (K.pt (K.cd x)) - c.s ^ k * f'' (K.pt (K.cd x)) = 0 := e
  rw [(K.bij.2 x hx).2.1] at e
  exact mul_left_cancel₀ (pow_ne_zero k c.ok.2.2.2.1) (sub_eq_zero.1 e)
theorem mvPolynomialGt_16 {κ : Type} {j : ℕ} {θ θ' : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {P : MvPolynomial κ ℂ} (h : K.idealInProof_4 c k θ θ') (p : P.IsHomogeneous j) :
    K.J c (k * j) (fun y => MvPolynomial.eval (θ y) P) fun y => MvPolynomial.eval (θ' y) (P.map (c.σ : ℂ →+* ℂ)) := by
  obtain ⟨S, m, o⟩ := ring K c
  have e : ∀ (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (K.hat (k * j) fun y => MvPolynomial.eval (θ y) P) =
      fun q => MvPolynomial.eval (fun i => K.hat k (θ · i) q) P := fun θ P p => funext fun q =>
    (congrArg (· * _) (pow_mul _ _ _)).trans (hom p _ _)
  rw [HasDerivAtCondition.J, e θ P p, e θ' _ (p.map _), ← m]
  clear p
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.map_C, MvPolynomial.eval_C]; exact o a
  | add P Q a b => simp only [map_add]; exact add_mem a b
  | mul_X P i a => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]; exact mul_mem a ((m _ _).2 (h i))

variable (auImpl : SubfieldCountableCondition) (ch : EqvSymCondition)
include auImpl ch
omit K in
theorem expInProof_50 : SubgroupEquivSubmoduleCondition ((D.natDegreeNeEval_2 c.y).map c.σ) (D.natDegreeNeEval_2 c.y') c.h := by
  obtain ⟨hy, hy', a, -, e⟩ := c.ok
  have p : (D.natDegreeNeEval_2 c.y).map c.σ * (D.natDegreeNeEval_2 c.y).map c.σ = (D.natDegreeNeEval_2 c.y).map c.σ := by rw [← aevalEquivEqMinpoly, interIdentity hy]
  have q := interIdentity hy'
  rw [mul_assoc] at e
  have t : ∀ y ∈ D.X, (D.natDegreeNeEval_2 y).trace = (D.natDegreeNeEval_2 D.y₀).trace := fun y h => by
    have := castIdentity_8 (M := 1) (chartMulIdentity ch auImpl h) (by rw [one_mul, interIdentity mvPolynomialEqSum])
    rwa [mul_one, mul_nonsing_inv _ (chartMulIdentity ch auImpl h).u, mul_one, mul_one] at this
  have t' : ((D.natDegreeNeEval_2 c.y).map c.σ).trace = (D.natDegreeNeEval_2 c.y').trace := by
    obtain ⟨m, hm, -⟩ := traceLeCard (interIdentity hy)
    rw [t _ hy', ← t _ hy, hm, ← map_natCast c.σ, ← hm]
    exact (map_sum c.σ _ _).symm
  generalize (D.natDegreeNeEval_2 c.y).map c.σ = P at *
  generalize D.natDegreeNeEval_2 c.y' = Q at *
  obtain ⟨m, h1, h2⟩ := traceLeCard (A := Q - c.h * (P * (c.h⁻¹ * Q))) (by
    have e' : ∀ X, Q * (c.h * (P * X)) = c.h * (P * X) := fun X => by rw [← mul_assoc c.h, ← mul_assoc, e]
    simp only [mul_sub, sub_mul, mul_assoc, q, e', nonsing_inv_mul_cancel_left _ _ a.1, AutomorphicForms.P.mulIdentity_62 p, sub_self, sub_zero])
  rw [trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, e, trace_mul_comm,
    nonsing_inv_mul_cancel_left _ _ a.1, t', sub_self] at h1
  exact ⟨a.1, p, q, e, (nonsing_inv_mul_cancel_left _ _ a.1).symm.trans
    (congrArg (c.h⁻¹ * ·) (sub_eq_zero.1 (h2 (Nat.cast_eq_zero.1 h1.symm))).symm)⟩
omit c in
theorem starIdentity_3 (hy : y ∈ D.X) : D.natDegreeNeEval_2 y * (E D y * K.B.map star) = E D y * K.B.map star ∧
    E D y * K.B.map star * (K.A.map star * D.natDegreeNeEval_2 y) = D.natDegreeNeEval_2 y ∧ K.A.map star * (E D y * K.B.map star) = 1 := by
  obtain ⟨p, q⟩ := starIdentity_12 K
  have b : D.natDegreeNeEval_2 D.y₀ * K.B.map star = K.B.map star := by rw [p, Matrix.mul_assoc, q, Matrix.mul_one]
  have a : K.A.map star * D.natDegreeNeEval_2 D.y₀ = K.A.map star := by rw [p, ← Matrix.mul_assoc, q, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← b, ← Matrix.mul_assoc (E D y), ← Matrix.mul_assoc, (chartMulIdentity ch auImpl hy).a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.B.map star), ← p, AutomorphicForms.P.natDegreeEqEval ch auImpl hy,
      mul_nonsing_inv_cancel_left _ _ (chartMulIdentity ch auImpl hy).u]
  · rw [← a, Matrix.mul_assoc, ← Matrix.mul_assoc (D.natDegreeNeEval_2 _), (chartImpl ch auImpl hy).2.2, b, q]
theorem fieldIdentity : c.h * (E D c.y * K.B.map star).map c.σ =
    E D c.y' * K.B.map star * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ) := by
  rw [← (starIdentity_3 K auImpl ch c.ok.1).1, aevalEquivEqMinpoly _ (D.natDegreeNeEval_2 _), Matrix.mul_assoc _ c.h, ← Matrix.mul_assoc c.h, ← (expInProof_50 c auImpl ch).a,
    Matrix.mul_assoc (D.natDegreeNeEval_2 _), ← Matrix.mul_assoc (K.A.map star), ← Matrix.mul_assoc (_ * K.B.map star),
    (starIdentity_3 K auImpl ch c.ok.2.1).2.1]
theorem lamIdentity_35 : ∃ d : numberFieldHeight D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ d.h = c.h⁻¹.map c.σ.symm ∧
    c.σ (K.lam d) * K.lam c = 1 ∧ (∀ k f f', K.J c k f f' ↔ K.J d k f' f) ∧ (∀ x, d.τ (c.τ x) = x) ∧ ∀ x, c.τ (d.τ x) = x := by
  obtain ⟨hy, hy', a, s, -⟩ := c.ok
  let d : numberFieldHeight D := ⟨c.σ.symm, c.y', c.y, c.h⁻¹.map c.σ.symm, c.σ.symm c.s⁻¹, hy', hy,
    mapMatrixInProof_2 (c.σ.symm : ℂ →+* ℂ) (mulEqLie a (mul_nonsing_inv _ a.1)), (map_ne_zero _).2 (inv_ne_zero s), by
      have := congrArg (·.map c.σ.symm) (expInProof_50 c auImpl ch).b
      simp only [aevalEquivEqMinpoly] at this
      rwa [show ((D.natDegreeNeEval_2 c.y).map c.σ).map c.σ.symm = D.natDegreeNeEval_2 c.y from isSmoothForm c.σ.symm _, ← mul_assoc] at this⟩
  have t1 : ∀ x, d.τ (c.τ x) = x := fun x => Prod.ext (c.σ.symm_apply_apply _) ((fEqInProof _ _ _).symm.trans (by
    show _ ∘ (c.h⁻¹ *ᵥ c.h *ᵥ _) = _
    rw [mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
    exact funext fun i => c.σ.symm_apply_apply _))
  have t2 : ∀ x, c.τ (d.τ x) = x := fun x => Prod.ext (c.σ.apply_symm_apply _) (by
    show c.h *ᵥ (c.σ ∘ (c.h⁻¹.map c.σ.symm *ᵥ _)) = _
    rw [fEqInProof, isSmoothForm, mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec]
    exact funext fun i => c.σ.apply_symm_apply _)
  refine ⟨d, rfl, rfl, rfl, rfl, ?_, fun k f f' => ?_, t1, t2⟩
  · show c.σ (c.σ.symm c.s⁻¹ * (K.A.map star * c.h⁻¹.map c.σ.symm * (E D c.y' * K.B.map star).map c.σ.symm).det) *
      (c.s * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ).det) = 1
    rw [map_mul, c.σ.apply_symm_apply, mul_mul_mul_comm, inv_mul_cancel₀ s, one_mul, c.σ.map_det, ← det_mul,
      RingEquiv.mapMatrix_apply, aevalEquivEqMinpoly, aevalEquivEqMinpoly, isSmoothForm, isSmoothForm, Matrix.mul_assoc, ← fieldIdentity K c auImpl ch, Matrix.mul_assoc,
      ← Matrix.mul_assoc c.h⁻¹, nonsing_inv_mul _ a.1, Matrix.one_mul, ← aevalEquivEqMinpoly, (starIdentity_3 K auImpl ch hy).2.2, matrixEqOne_31, det_one]
  rw [powIff_67, powIff_67]
  refine ⟨fun ⟨p, q, h⟩ => ⟨q, p, fun w => c.σ.injective ?_⟩, fun ⟨q, p, h⟩ => ⟨p, q, fun w => ?_⟩⟩
  · show c.σ (c.σ.symm _) = c.σ (c.σ.symm c.s⁻¹ ^ k * jjImpl K _ k f c.y)
    rw [map_mul, map_pow, h, c.σ.apply_symm_apply, c.σ.apply_symm_apply, List.map_map, List.map_id'' (f := c.τ ∘ d.τ) t2, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ s, one_pow, one_mul]
  · have : c.σ (c.σ.symm (jjImpl K _ k f' c.y')) = c.σ (c.σ.symm c.s⁻¹ ^ k * jjImpl K _ k f c.y) := congrArg c.σ (h (w.map c.τ))
    rw [map_mul, map_pow, c.σ.apply_symm_apply, c.σ.apply_symm_apply, List.map_map, List.map_id'' (f := d.τ ∘ c.τ) t1] at this
    rw [this, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ s, one_pow, one_mul]
theorem existsLamF (d : numberFieldHeight D) (e : d.y = c.y') : ∃ e : numberFieldHeight D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧
    e.h = d.h * c.h.map d.σ ∧ e.s = d.σ c.s * d.s ∧ K.lam e = d.σ (K.lam c) * K.lam d ∧
    ∀ k f f' f'', K.J c k f f' → K.J d k f' f'' → K.J e k f f'' := by
  refine ⟨⟨c.σ.trans d.σ, c.y, d.y', d.h * c.h.map d.σ, d.σ c.s * d.s, c.ok.1, d.ok.2.1,
    mulAssocMulNonsingInvCancelLeft d.ok.2.2.1 (mapMatrixInProof_2 (d.σ : ℂ →+* ℂ) c.ok.2.2.1), mul_ne_zero ((map_ne_zero _).2 c.ok.2.2.2.1) d.ok.2.2.2.1, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, ?_, fun k f f' f'' => ?_⟩
  · show _ * ((D.natDegreeNeEval_2 c.y).map c.σ).map d.σ = _ * ((D.natDegreeNeEval_2 c.y).map c.σ).map d.σ
    rw [mul_assoc, mul_assoc, ← aevalEquivEqMinpoly, ← (expInProof_50 c auImpl ch).a, aevalEquivEqMinpoly _ (D.natDegreeNeEval_2 _), ← e, ← mul_assoc d.h, ← mul_assoc, (expInProof_50 d auImpl ch).a]
  · show d.σ c.s * d.s * (K.A.map star * (d.h * c.h.map d.σ) * ((E D c.y * K.B.map star).map c.σ).map d.σ).det =
      d.σ (c.s * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ).det) *
        (d.s * (K.A.map star * d.h * (E D d.y * K.B.map star).map d.σ).det)
    rw [map_mul, mul_mul_mul_comm, d.σ.map_det, mul_comm (det _), ← det_mul, RingEquiv.mapMatrix_apply,
      Matrix.mul_assoc (_ * d.h), ← aevalEquivEqMinpoly, e, ← fieldIdentity K c auImpl ch, aevalEquivEqMinpoly _ c.h]
    simp only [Matrix.mul_assoc]
  · rw [powIff_67, powIff_67, powIff_67]
    refine fun ⟨p, _, h⟩ ⟨_, q, h'⟩ => ⟨p, q, fun w => ?_⟩
    rw [e] at h'
    show d.σ (c.σ (jjImpl K w k f c.y)) = (d.σ c.s * d.s) ^ k * jjImpl K _ k f'' d.y'
    rw [h, map_mul, map_pow, h', List.map_map, mul_pow, mul_assoc]
    congr 4
    exact funext fun x => Prod.ext rfl ((congrArg (d.h *ᵥ ·) (fEqInProof _ _ _)).trans (mulVec_mulVec _ _ _))
theorem lamInProof_71 (rangeLeStar : N.NumberFieldSubmoduleCondition) (e : c.σ = .refl ℂ) : ComapIdentitySubmoduleCondition D c.h c.y c.y' ∧
    ∀ k f', AnalyticAtCondition_2 D f' c.y' → K.J c k (K.lam c ^ k • isHomogeneousEqEval_3 D c.h k f') f' := by
  have m := expInProof_50 c auImpl ch
  obtain ⟨σ, y, y', G, s, hy, hy', a, s0, o⟩ := c
  obtain rfl : σ = .refl ℂ := e
  obtain ⟨d1, d2⟩ : D.pm y * G⁻¹ * D.pm y' = D.pm y * G⁻¹ ∧ D.pm y' * G * D.pm y = D.pm y' * G := mulIdentity_31 (RingHom.id ℂ) a m
  have q : N.AddEqOfEqSubTransposePowTheory.idealSpan_2 (ad D.L ℂ (G *ᵥ comapIdentity y)) = G * D.pm y * G⁻¹ :=
    (mul_nonsing_inv_cancel_right G _ a.1).symm.trans (congrArg (· * G⁻¹) (N.AddEqOfEqSubTransposePowTheory.idealSpanIdentity_9 (a.2 _).symm))
  have t : ComapIdentitySubmoduleCondition D G y y' := ⟨hy', N.AddEqOfEqSubTransposePowTheory.vIdentity_15 (N.AddEqOfEqSubTransposePowTheory.linearMapIff (N.AddEqOfEqSubTransposePowTheory.expIdentity hy') (by
    rw [q, mul_assoc G, mul_assoc G]
    exact congrArg _ d1) (by
      rw [q, ← mul_assoc, ← mul_assoc]
      exact (congrArg (· * G⁻¹) d2).trans (mul_nonsing_inv_cancel_right G _ a.1)))⟩
  refine ⟨t, fun k f' h => ?_⟩
  have C := ofRealIdentity auImpl ch rangeLeStar D K G a
  rw [powIff_67]
  refine ⟨constSmul_2 ((C y hy y' t).2.2.2 k f' h).1 _, h, fun w => (mulIdentity_1028 K hy ((C y hy y' t).2.2.2 k f' h).1 _ w).trans ?_⟩
  have n := castGtNeZero_2 ch auImpl hy a t
  have := (subringClosure_3 (V := K.V) (σ := .refl ℂ) (τ := fun x => (x.1, G *ᵥ x.2)) (p := (1, K.cd y)) (p' := ((D.castGt G y)⁻¹, K.cd y'))
    {b | ∃ u, AnalyticAtCondition_2 D u y' ∧ b = (K.hat k (isHomogeneousEqEval_3 D G k u), K.hat k u)} (by
      rintro _ ⟨u, hu, rfl⟩
      have h1 := ((C y hy y' t).2.2.2 k u hu).1
      have h2 := addIdentity_324 K (k := k) hy' hu (D.castGt G y)⁻¹
      refine ⟨analyticAtInProof_3 K hy h1 _, analyticAtInProof_3 K hy' hu _, ?_, fun x => ⟨_, Subring.subset_closure ⟨_, analyticAtConstCompOfEq K hy' (inv_ne_zero n)
        ((analyticAtInProof_10 (analyticAtInProof_12 K) (analyticAtInProof_3 K hy' hu _)).congr (h2 (x.1, G *ᵥ x.2))), rfl⟩,
          (addIdentity_324 K hy h1 _ x).trans (tendstoContinuousAtSndEq K hy ?_ _), h2 _⟩⟩
      · show 1 ^ k * isHomogeneousEqEval_3 D G k u (K.pt (K.cd y)) = _ ^ k * u (K.pt (K.cd y'))
        rw [(K.bij.2 y hy).2.1, (K.bij.2 y' hy').2.1, isHomogeneousEqEval_3, (C y hy y' t).1, one_pow, one_mul, inv_pow, div_eq_inv_mul]
      · obtain ⟨φ, hu⟩ := hu
        filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually ((C y hy y' t).2.1 _ (InlCondition.isOpenMemTarget ch hu hy')),
          self_mem_nhdsWithin] with z r hz
        rw [Pi.add_apply, ((C z hz _ (r a).1).2.2.2 k u ⟨φ, (r a).2.2⟩).2]
        simp only [isHomogeneousEqEval_3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc])
    _ (Subring.subset_closure ⟨f', h, rfl⟩)).2.2 w
  refine (congrArg₂ (· ^ k * ·) (congrArg (s * ·) ((congrArg det (Matrix.mul_assoc _ _ _).symm).trans (castGtEqStar K G y).symm))
    (this.trans (evalIff K hy' h _ _))).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel_right₀ n]
  rfl

omit K c in
theorem valuationIdentityLamIdentity (rangeLeStar : N.NumberFieldSubmoduleCondition) : LamBijectiveCondition := fun D K c => by
  obtain ⟨d, d1, d2, d3, mulLePow, valuationIdentity_8, valueEqZero_18, t1, t2⟩ := lamIdentity_35 K c auImpl ch
  have sc : Function.Surjective c.τ := fun x => ⟨_, t2 x⟩
  refine ⟨right_ne_zero_of_mul_eq_one valuationIdentity_8, ⟨Function.LeftInverse.injective t1, sc⟩,
    sMemEval (c.σ : ℂ →+* ℂ) c.ok.1 c.ok.2.2.1 (expInProof_50 c auImpl ch), fun k f f' h => ?_, fun _ _ _ _ _ _ => mvPolynomialGt_16 K c, fun t n => ?_,
    ⟨d, d1, d2, d3, mulLePow, valuationIdentity_8, valueEqZero_18⟩, existsLamF K c auImpl ch, fun e => ?_, fun G a y hy y' t => ?_⟩
  · obtain ⟨S, m, o⟩ := ring K c
    refine ⟨((powIff_67 K c).1 h).1, ((powIff_67 K c).1 h).2.1, ?_, fun _ => fIff_2 K c sc h, fun l g g' a h' => ⟨?_, ?_⟩⟩
    · have : c.σ (1 ^ k * f (K.pt (K.cd c.y))) = c.s ^ k * f' (K.pt (K.cd c.y')) := h.2.2 []
      rwa [(K.bij.2 _ c.ok.1).2.1, (K.bij.2 _ c.ok.2.1).2.1, one_pow, one_mul] at this
    · have e : ∀ f g : DerivationMatrixCondition D, K.hat (k + l) (f * g) = K.hat k f * K.hat l g := fun f g => funext fun q =>
        (congrArg (· * _) (pow_add _ _ _)).trans (mul_mul_mul_comm _ _ _ _)
      rw [HasDerivAtCondition.J, e, e]
      exact (m _ _).1 (mul_mem ((m _ _).2 h) ((m _ _).2 h'))
    · rintro rfl
      have e : ∀ (a : ℂ) (f g : DerivationMatrixCondition D), K.hat k (a • f + g) = (fun _ => a) * K.hat k f + K.hat k g := fun a f g =>
        funext fun q => (mul_add _ _ _).trans (congrArg (· + _) (mul_left_comm _ _ _))
      rw [HasDerivAtCondition.J, e, e]
      exact (m _ _).1 (add_mem (mul_mem (o a) ((m _ _).2 h)) ((m _ _).2 h'))
  · refine ⟨⟨c.σ, c.y, c.y', c.h, c.s * t, c.ok.1, c.ok.2.1, c.ok.2.2.1, mul_ne_zero c.ok.2.2.2.1 n, c.ok.2.2.2.2⟩,
      rfl, rfl, rfl, rfl, rfl, fun k f f' => ?_⟩
    have e : ∀ (h : AnalyticAtCondition_2 D f' c.y') w, (c.s * t) ^ k * jjImpl K w k f' c.y' = c.s ^ k * jjImpl K w k (t ^ k • f') c.y' :=
      fun h w => by rw [mulIdentity_1028 K c.ok.2.1 h, mul_pow, mul_assoc]
    rw [powIff_67, powIff_67]
    refine ⟨fun ⟨p, q, h⟩ => ⟨p, constSmul_2 q _, fun w => (h w).trans (e q _)⟩, fun ⟨p, q, h⟩ => ?_⟩
    have q' := constSmul_2 q (t ^ k)⁻¹
    rw [inv_smul_smul₀ (pow_ne_zero k n)] at q'
    exact ⟨p, q', fun w => (h w).trans (e q' _).symm⟩
  · obtain ⟨t, h⟩ := lamInProof_71 K c auImpl ch rangeLeStar e
    refine ⟨t, fun k f f' => ⟨fun j => ?_, fun ⟨p, q⟩ => AnalyticAtFilterCondition.congr (h k f' p) (tendstoContinuousAtSndEq K c.ok.1 q.symm _) .rfl⟩⟩
    have p := ((powIff_67 K c).1 j).2.1
    exact ⟨p, d3 ▸ (fIff_2 K d (fun x => ⟨_, t1 x⟩) ((valueEqZero_18 _ _ _).1 j)).1 ((valueEqZero_18 _ _ _).1 (h k f' p))⟩
  · have n := castGtNeZero_2 ch auImpl hy a t
    exact ⟨⟨.refl ℂ, y, y', G, (D.castGt G y)⁻¹, hy, t.1, a, inv_ne_zero n, (mul_assoc _ _ _).trans (AutomorphicForms.P.valuationStrictBound hy a t).a⟩,
      rfl, rfl, rfl, rfl, (congrArg (_ * ·) ((congrArg det (Matrix.mul_assoc _ _ _).symm).trans (castGtEqStar K G y).symm)).trans
        (inv_mul_cancel₀ n)⟩

end PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory
