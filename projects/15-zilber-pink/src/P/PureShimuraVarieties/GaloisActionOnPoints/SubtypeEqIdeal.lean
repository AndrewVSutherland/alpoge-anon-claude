import P.PureShimuraVarieties.GaloisActionOnPoints.MaxFactorial

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.S
open Matrix Complex Filter Topology MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData)
open AutomorphicForms.P (E subalgebraInProof_6 chartMulIdentity chartImpl mulEqArithmeticAction arithmeticActionMembership mvPolynomialEqSum)
variable {D : Dt} (K : HasDerivAtCondition D) {x y : MatrixMvPolynomialCondition D.n ℝ} {f : DerivationMatrixCondition D} {k m r : ℕ} {S : Set (MatrixMvPolynomialCondition D.n ℝ)} {s : ℂ}

theorem analyticAtGtStarIdentity (M : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (fun q => (M * K.starIdentity_3 q).det) q :=
  (detMemAdjugate (𝓡 := subalgebraInProof_66 q) (F := fun q => M * K.starIdentity_3 q) fun _ _ => rootMultiplicityEqD (fun _ => analyticAt_const) fun l => rootMultiplicityEqD
    (N.AddEqOfEqSubTransposePowTheory.ElimSubmonoidCondition.e2 (v := fun q : ℂ × (Fin K.N → ℂ) => K.B *ᵥ q.2) (fun i => rootMultiplicityEqD (W := fun j _ => K.B i j) (W' := fun j (q : ℂ × (Fin K.N → ℂ)) => q.2 j) (fun _ => analyticAt_const)
      (analyticAt_pi_iff.1 analyticAt_snd)) l) fun _ => analyticAt_const).1
theorem surjectiveMvPolynomial (mvPolynomialEqEval_2 : ModelHeightCondition) (s0 : s ≠ 0) (v : Fin K.N → ℂ) : Function.Surjective (K.V · (s, v)) := fun ⟨a, w⟩ => by
  have := ((mvPolynomialEqEval_2 D K).2.1 (s, v)).1.map_add (a / s, 0) (0, K.B *ᵥ w)
  refine ⟨_, this.trans ?_⟩
  rw [((mvPolynomialEqEval_2 D K).2.1 (s, v)).2]
  simp [HasDerivAtCondition.V, L.valueEqZero, mul_div_cancel₀ _ s0]

variable {θ θ' : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {G G' : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℂ}
theorem cardBound (withReducibleInProof_5 : SubringCondition_9) (mvPolynomialEqEval_2 : ModelHeightCondition) (j2Impl : LamBijectiveCondition) (analyticAtConst : MvPolynomialSubringCondition_2) (c : numberFieldHeight D) (j1Impl : K.idealInProof_4 c k θ θ')
    (hValuationSubringGtPowerSeries : ∀ a b, K.J c (k * m) (G · a b) (G' · a b)) (op : submoduleInProof_28 D S) (pc : IsPreconnected S) (m0 : c.y' ∈ S)
    (ho : ∀ x ∈ S, (∀ i, AnalyticAtCondition_2 D (θ' · i) x) ∧ ∀ a b, AnalyticAtCondition_2 D (G' · a b) x) : ∀ q ∈ addSubgroupLam K S,
    (∀ P, (∀ q ∈ addSubgroupLam K D.X, eval (fun i => K.hat k (θ · i) q) P = 0) → eval₂ (c.σ : ℂ →+* ℂ) (fun i => K.hat k (θ' · i) q) P = 0) ∧
    ∀ Q, (∀ q ∈ addSubgroupLam K D.X, aevalIdentityEqArithmeticAction K Q k m (.id ℂ) 1 θ G (subringIdentity K · q) q) →
      aevalIdentityEqArithmeticAction K Q k m c.σ c.h θ' G' (fun L => K.lam c * q.1⁻¹ * (L.map c.σ * c.h⁻¹ * K.starIdentity_3 q).det) q := fun q hq => by
  obtain ⟨⟨hAnalyticAtConst, s0⟩, a1, a2, -⟩ := withReducibleInProof_5 _ _ K.V (mvPolynomialEqEval_2 D K).1 c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Subring ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ F F', (F, F') ∈ 𝒮 ↔
      K.G c F F' ∧ AnalyticOnNhd ℂ F' (addSubgroupLam K S) := ⟨hAnalyticAtConst ⊓ ⨅ q : addSubgroupLam K S, (subalgebraInProof_66 q.1).toSubring.comap (RingHom.snd _ _),
    fun F F' => and_congr (s0 _) (Subring.mem_iInf.trans Subtype.forall)⟩
  have T : ∀ a ∈ 𝒮, (∀ q ∈ addSubgroupLam K D.X, a.1 q = 0) → a.2 q = 0 := fun a u z =>
    ((hS a.1 a.2).1 u).2.eqOn_zero_of_preconnected_of_eventuallyEq_zero (z₀ := (c.s, K.cd c.y')) ((isConnected_compl_singleton_of_one_lt_rank
      (by simp) 0).isPreconnected.prod (pc.image _ (K.analyticAtGtPolynomial.2.mono fun x h => (op x h).1))) ⟨c.ok.2.2.2.1, _, m0, rfl⟩
      ((a2 _ _ ((hS a.1 a.2).1 u).1).2.2.2 ((surjectiveMvPolynomial K mvPolynomialEqEval_2 c.ok.2.2.2.1 _).comp (j2Impl D K c).2.1.2)
        (Eventually.mono (prodMemNhdsIsOpenNeMem K submoduleInProof_117 c.ok.1 one_ne_zero) z)) hq
  have cs := fun a => (hS _ _).2 ⟨a1 a, analyticOnNhd_const⟩
  have analyticAtGtPolynomial : ∀ k f, (∀ x ∈ S, AnalyticAtCondition_2 D f x) → AnalyticOnNhd ℂ (K.hat k f) (addSubgroupLam K S) := fun k f h => by
    rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
    exact analyticAtInProof_3 K (op x hx).1 (h x hx)
  have h1 := fun i => (hS _ _).2 ⟨j1Impl i, analyticAtGtPolynomial _ _ fun x h => (ho x h).1 i⟩
  have h2 := fun i j => (hS _ _).2 ⟨hValuationSubringGtPowerSeries i j, analyticAtGtPolynomial _ _ fun x h => (ho x h).2 i j⟩
  have h3 : ∀ l F F', (F, F') ∈ 𝒮 → (natDegreeBound K.V (0, 1 *ᵥ Pi.single l 1) F, natDegreeBound K.V (0, c.h *ᵥ Pi.single l 1) F') ∈ 𝒮 :=
    fun l F F' u => by
      have e : c.τ (0, 1 *ᵥ Pi.single l 1) = (0, c.h *ᵥ Pi.single l 1) := Prod.ext (map_zero c.σ)
        (congrArg (c.h *ᵥ ·) (funext fun i => by simp [Pi.single_apply, one_apply, apply_ite c.σ]))
      exact (hS _ _).2 ⟨e ▸ (a2 _ _ ((hS _ _).1 u).1).1 _, fun q h => analyticAtGtFderiv (((hS _ _).1 u).2 q h) ((mvPolynomialEqEval_2 D K).1 _ _)⟩
  refine ⟨fun P => T _ (evalMembership (σ := c.σ) cs h1 P), fun Q => algebraicIndependentEqZero (Q := Q) (α := D.L.c) (B := K.B.map star) (k := k) (σ := c.σ) (ω := subringIdentity K) (ω' := fun L q => K.lam c * q.1⁻¹ *
    (L.map c.σ * c.h⁻¹ * K.starIdentity_3 q).det) cs T h1 h2 (fun l i => h3 l _ _ (h1 i)) (fun l i j => h3 l _ _ (h2 i j)) fun L =>
      (hS _ _).2 ⟨?_, fun q h => (analyticAt_const.mul (analyticAt_fst.inv h.1)).mul (analyticAtGtStarIdentity K _ q)⟩⟩
  obtain ⟨f1, f2, f3Impl⟩ := analyticAtConst D K c
  exact (a2 _ _ ((s0 _).1 (mul_mem ((s0 (_, _)).2 ((a2 _ _ f3Impl).2.1 one_ne_zero)) (detMembership (σ := c.σ) (fun a => (s0 _).2 (a1 a))
    (fun i a => (s0 (_, _)).2 (f2 i a)) L)))).2.2.1 _ _ .rfl
      (((analyticAtGtStarIdentity K _ _).continuousAt.eventually_ne f1).mono fun q h => detIdentity_6 h _ _ _ _ _)

theorem subtypeEqIdeal (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition) (withReducibleInProof_5 : SubringCondition_9) (mvPolynomialEqEval_2 : ModelHeightCondition) (j2Impl : LamBijectiveCondition) (subIsSymm : MatrixSubmoduleCondition_2) (it : DifferentiableAnalyticOnNhdCondition) (analyticAtConst : MvPolynomialSubringCondition_2) : FullCondition_2 := by
  intro D K k r θ bs c θ' m G G' S hG j1Impl hValuationSubringGtPowerSeries op pc m0 ho x hx
  have sp := cardBound K withReducibleInProof_5 mvPolynomialEqEval_2 j2Impl analyticAtConst c j1Impl hValuationSubringGtPowerSeries op pc m0 ho
  have hX := (op x hx).1
  refine ⟨fun 𝒯 b ⟨T, t1, t2⟩ n => ?_, fun y hy d ⟨a, a0, e⟩ => ?_⟩
  · obtain ⟨y, hy, s, s0, e⟩ := b.model.image (c.σ.symm ∘ θ' x) (fun z => n (funext fun i => by simpa using congrFun z i))
      ⟨T, t1, (map_prod c.σ.symm _ _).symm.trans_ne ((map_ne_zero _).2 t2)⟩ fun j P p z => by
        have := (sp (1, K.cd x) ⟨one_ne_zero, x, hx, rfl⟩).1 P (by
          rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
          simp only [powIdentity_125 K hx]
          exact (hsmImpl p _ (θ x)).trans (by rw [z x hx, mul_zero]))
        simp only [powIdentity_125 K hX, one_pow, one_mul] at this
        refine (map_eq_zero (c.σ : ℂ →+* ℂ)).1 ((eval₂_comp_left _ (.id ℂ) _ P).trans (Eq.trans ?_ this))
        exact congrArg (eval₂ _ · P) (funext fun i => c.σ.apply_symm_apply _)
    refine ⟨y, hy, (c.σ s)⁻¹, by simpa using s0, funext fun i => (eq_inv_mul_iff_mul_eq₀ (by simpa using s0)).2 ?_⟩
    exact (map_mul c.σ _ _).symm.trans (c.σ.symm_apply_eq.1 (congrFun e i)).symm
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a bs.2.1
  have s0 := ne_zero_pow bs.2.1.ne' a0
  obtain ⟨ho', Q, hQ⟩ := bindEqAdd K ch auImpl it mvPolynomialEqEval_2 subIsSymm bs hG
  obtain ⟨R, hR⟩ := idealInclusion K mvPolynomialEqEval_2 Q k m
  have etaleLam : (fun i => K.hat k (θ' · i) (s, K.cd x)) = c.σ ∘ fun i => K.hat k (θ · i) (1, K.cd y) := by
    simp only [powIdentity_125 K hX, powIdentity_125 K hy, one_pow, one_mul]
    exact e.symm
  have S2Impl := (sp (s, K.cd x) ⟨s0, x, hx, rfl⟩).2 Q hQ
  rw [aevalIdentityEqArithmeticAction, etaleLam] at S2Impl
  have eg := (powIdentity_188 K (k := k * m) (s := 1) hy G).trans (by rw [one_pow, one_smul] : _ = G y)
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax⟩ := valuationIdentity_4 c.σ bs.2.1 (hQ (1, K.cd y) ⟨one_ne_zero, y, hy, rfl⟩) S2Impl
    ((congrArg det (powIdentity_188 K hX G')).trans_ne ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d)))
    (mul_ne_zero (j2Impl D K c).1 (inv_ne_zero s0)) c.ok.2.2.1.1 (starIdentity_12 K).2
    (by simp only [subringIdentity, reindexEqFromCols K hy, (starIdentity_3 K hy ch auImpl).2.2, det_one, inv_one, one_mul])
    ((congrArg _ (reindexEqFromCols K hX)).trans (starIdentity_3 K hX ch auImpl).2.2) (eg.symm ▸ vEqZero K hy ch auImpl (hG.2 y hy).1) fun _ => rfl
  have mvPolynomialEval := w2Impl
  rw [eg, powIdentity_188 K hX] at mvPolynomialEval
  have d1 : (G y).det ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d (by
    rw [← det_smul, ← mvPolynomialEval, det_mul]
    exact mul_eq_zero_of_right _ ((c.σ.map_det _).symm.trans (by rw [z, map_zero])))
  have c1 := hR (.id ℂ) 1 θ G _ 1 det_one submoduleInProof_117 ho' (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d1
  have c2 := hR c.σ c.h θ' G' S w w1Impl op ho (fun q h => ⟨_, (sp q h).2 Q hQ⟩) s s0 x hx d
  simp only [detIdentity_2] at c1
  refine ⟨⟨c.σ, y, x, c.h * w, s, hy, hX, N.AddEqOfEqSubTransposePowTheory.mulAssocMulNonsingInvCancelLeft c.ok.2.2.1 ⟨w1Impl ▸ isUnit_one, submoduleExpSym⟩, s0, ?_⟩, rfl, rfl, rfl,
    fun i => (withReducibleInProof_5 _ _ K.V (mvPolynomialEqEval_2 D K).1 _ _ _ _).2.2.2.1 (Set.range (fun j => (maxFactorial K k m θ G 1 j, maxFactorial K k m θ' G' w j)) ∪
      Set.range fun a : ℂ => (fun _ => a, fun _ => c.σ a)) ?_ (_, _) (.inl ⟨.inl i, rfl⟩), ?_, ?_⟩
  · have : D.natDegreeNeEval_2 x * (c.h * w * (E D y * K.B.map star).map c.σ) = c.h * w * (E D y * K.B.map star).map c.σ := by
      rw [submoduleInProof_20, reindexEqFromCols K hX, ← Matrix.mul_assoc (D.natDegreeNeEval_2 x), (starIdentity_3 K hX ch auImpl).1]
    rw [← (starIdentity_3 K hy ch auImpl).2.1, Matrix.map_mul (L := E D y * K.B.map star), Matrix.mul_assoc (D.natDegreeNeEval_2 x),
      ← Matrix.mul_assoc (c.h * w), ← Matrix.mul_assoc (D.natDegreeNeEval_2 x), this]
  · rintro _ (⟨j, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨(c1 j).1, (c2 j).1, val etaleLam w1Impl w2Impl j, fun z => ⟨_, evalMembership (σ := c.σ) (fun a => Subring.subset_closure (.inr ⟨a, rfl⟩))
        (fun j => Subring.subset_closure (.inl ⟨j, rfl⟩)) (R z j), (c1 j).2 z, (c2 j).2 z⟩⟩
    · exact ⟨analyticAt_const, analyticAt_const, rfl, fun z => ⟨0, zero_mem _, .of_forall fun _ => by simp [natDegreeBound],
        .of_forall fun _ => by simp [natDegreeBound]⟩⟩
  · show c.h * w * (G y).map c.σ = s ^ (k * m) • (c.h * G' x)
    rw [mul_assoc, mvPolynomialEval, Matrix.mul_smul]
  · refine (mul_pow _ _ _).trans ((congrArg (s ^ k * ·) hValuationEqMax).trans ?_)
    simp only [← mul_pow, mul_comm s, inv_mul_cancel_right₀ s0]

end PureShimura.GaloisActionOnPoints.S
