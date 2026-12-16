import P.IntegralShimuraModels.IntegralAffineCharts.SubringImageEquivalence

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.submoduleZMod_5
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData
open Subring (inclusion closure)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {y y' : MatrixMvPolynomialCondition D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : FlipCondition D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : valuationSubringInProof p} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l}
variable (A : W.FinFiniteDimensionalAlgebraicData H N)
include A
theorem etaleIff (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) {R : Type} [CommRing R] (φ : W.S j →+* R) : SubmoduleSubalgebraMonoConditionData (φ ∘ (W.P j).t) ↔ φ.Etale :=
  ((mvPolynomialEval_4 _ _ _ (A.etaleLam j).1).2.2.2.1 R φ).1
theorem existsReflToRingEquiv {γ : memPts D.n} (m : γ ∈ D.subMembership 3) : ∃ y y' u, C.SrcTgtCoreConditionToRData (.refl ℂ) y y' u ∧ W.ClosedAppSubAppData (.refl ℂ) u (W.π (isAlgebraicIff γ.1)).toRingEquiv := by
  obtain ⟨y, k, -⟩ := A.den ∅
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) (reflGt (inv_mem m) k)
  refine ⟨_, _, _, reflGt (inv_mem m) k, ?_⟩
  rwa [show (W.π (isAlgebraicIff γ.1)).toRingEquiv = Ψ from RingEquiv.ext fun a => A.ext fun x z e => by
    obtain ⟨M, L, h⟩ := A.maxIdentity a
    have := (t.lv M L a).2 h _ _ _ z (reflGt (inv_mem m) (arithmeticActionMembership m e.1)) expSym_3 ((A.subringIff_8 m e.1).1 e)
    rwa [← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval] at this]
theorem inclusionEtale_2 (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (k : DenEqvCondition D D d α) (h : CsImpl W j j' α S) (r : W.subringInProof_54 V M j S) : (inclusion h.1).Etale := by
  have eSImpl := (etaleIff A mvPolynomialEval_4 _).2 r.etaleLam
  obtain ⟨⟨e, du⟩, q⟩ := aevalEqPolynomial _ _ _ eSImpl
  have hd : ∀ b (a : S), W.d j b a = e b a := fun b a => by
    have := (q e du).2 W.F S.subtype ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom)
      (fun x y => ((W.d j b).leibniz x.1 y.1).trans (by rw [smul_eq_mul, smul_eq_mul, mul_comm y.1]; rfl)) a
    refine this.trans ((Finset.sum_congr rfl fun c _ => ?_).trans (Finset.sum_ite_eq_of_mem _ b (fun c => (e c a).1) (Finset.mem_univ b)))
    rw [show ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom) ((inclusion r.le ∘ (W.P j).t) c) = _ from
      ((A.etaleLam j).2.2.2.1 b _).symm, ((A.etaleLam j).2.1.dt b c).1]
    split_ifs <;> simp
  let φ : W.S j' →+* S := ((W.π α : W.F →+* W.F).comp (W.S j').subtype).codRestrict S fun a => h.1 ⟨a, a.2, rfl⟩
  obtain ⟨ρ, hρ⟩ := matrixZModEqOne (A.etaleLam j').2.1 (A.etaleLam j').2.2.1.1
  have m := (A.hk j j' d α k).1
  let ci : FlipCondition s.N S := of fun a b => ⟨_, (h.2 a b).1⟩
  have J : (of fun b i => e i (φ ((W.P j').t b))) * ((W.P j).l.map (inclusion r.le) * (ci * ρ.map φ : Matrix _ _ S) : Matrix _ _ S) = 1 :=
    Matrix.map_injective S.subtype_injective (by
      dsimp only
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, Matrix.map_one _ (map_zero _) (map_one _)]
      refine (congrArg₂ _ ((congrArg₂ _ (Matrix.ext fun b i => (hd i _).symm) rfl).trans m.jac.symm) rfl).trans ?_
      rw [Matrix.mul_assoc]
      refine (congrArg₂ _ rfl (mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 m.lie.1))).trans ?_
      exact Matrix.map_mul.symm.trans (by rw [hρ, Matrix.map_one _ (map_zero _) (map_one _)]))
  exact inclusionEtale_3 (φ := φ) (fun _ => rfl) _ ((etaleIff A mvPolynomialEval_4 φ).1 (((mvPolynomialEval_4 _ _ _ eSImpl).2.2.2.2 inferInstance).2 e _ du
    ((isUnit_transpose _).1 (.of_mul_eq_one _ J))))
theorem existsIsNoetherianRingIsIntegrally (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (r : W.subringInProof_54 V M' j' S') : ∃ e : W.pS α (W.S j') ≤ W.pS α S', IsNoetherianRing (W.pS α (W.S j')) ∧
    IsIntegrallyClosed (W.pS α (W.S j')) ∧ (inclusion e).Etale :=
  have q := mvPolynomialEval_4 _ _ _ (A.etaleLam j').1
  have := q.1
  have := (q.2.2.2.2 inferInstance).1
  ⟨Set.image_mono r.le, isNoetherianRing_of_ringEquiv _ (auxData (W.S j') _), .of_equiv (auxData (W.S j') _),
    inclusionEtale_3 (φ := (auxData S' _).toRingHom.comp (inclusion r.le)) (fun _ => rfl) _ (etaleInProof_3 r.etaleLam (.of_bijective (auxData S' _).bijective))⟩
variable (P : W.PrimeSubgroupEquivEtaleLamToData N v)
include P
theorem subringToRingHom (r : W.subringInProof_54 v.V M j S) (h : commuteInProof v.V σ) (k : C.SrcTgtCoreConditionToRData σ y y' u) (t : W.ClosedAppSubAppData σ u Ψ) : W.subringInProof_54 v.V M j (S.map Ψ.toRingHom) := by
  have fx : ∀ a ∈ W.S j, Ψ a = a := toRingHomBound A (submoduleMatrix_103 A P h) t
  have le : W.S j ≤ S.map Ψ.toRingHom := fun a m => ⟨a, r.le m, fx a m⟩
  have cs : coeffEqSupport W.F v.V.toSubring = (coeffEqSupport W.F v.V.toSubring).map Ψ.toRingHom :=
    le_antisymm (fun a m => ⟨_, (toSubringMembership_8 t h a m).2, Ψ.apply_symm_apply a⟩) (by rintro _ ⟨a, m, rfl⟩; exact (toSubringMembership_8 t h a m).1)
  obtain ⟨L, SL, g, continuousLinearMapProj_3, g0Impl, gi, genIdentity⟩ := r.idealMembership_2
  have lv := fun a => (t.lv M L a).1
  have fs : ∀ τ : ℂ ≃+* ℂ, W.submonoidAbsoluteValue (S.map Ψ.toRingHom) τ → W.submonoidAbsoluteValue S ((σ.trans τ).trans σ.symm) := fun τ f c m =>
    σ.symm_apply_eq.2 (f (sNeMass σ c) ⟨_, m, t.cs c _ rfl⟩)
  have leRflLtPowSelf : S.map Ψ.toRingHom ≤ W.subringInProof M := by rintro _ ⟨a, m, rfl⟩; exact (lv a).2 (SL m)
  refine ⟨le, ?_, fun b m => ?_, ⟨L, leRflLtPowSelf, Ψ g, (lv g).2 continuousLinearMapProj_3, (map_ne_zero Ψ).2 g0Impl, ?_, ?_⟩, fun τ => ⟨fun f => ?_, fun f => ?_⟩⟩
  · rw [show inclusion le = (auxData S Ψ.toRingHom).toRingHom.comp (inclusion r.le) from RingHom.ext fun a => Subtype.ext (fx a a.2).symm]
    exact etaleInProof_3 r.etaleLam (.of_bijective (auxData S _).bijective)
  · rw [cs, ← Subring.map_sup]
    exact ⟨Ψ.symm b, r.full ⟨(lv _).1 ((Ψ.apply_symm_apply b).symm ▸ m.1), mvPolynomialIffMatrix Ψ.symm.toRingHom (fun a n => (toSubringMembership_8 t h a n).2)
      (fun i l => Ψ.symm_apply_eq.2 (t.fx i l).symm) m.2⟩, Ψ.apply_symm_apply b⟩
  · rw [cs, ← Subring.map_sup, ← map_inv₀]
    exact isIntegralSubringMem Ψ.toRingHom (fun a m => sBound_4 ⟨a, m, rfl⟩) gi
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, e⟩ := genIdentity a m
    exact ⟨n, by simpa using mvPolynomialIffMatrix Ψ.toRingHom (fun a n => (toSubringMembership_8 t h a n).1) t.fx e⟩
  · obtain ⟨x, x', w, k1Impl, c1⟩ := (r.distIdentity_6 _).1 (fs τ f)
    obtain ⟨x₁, u₁, k2Impl, c2⟩ := existsExpSym k L.1 L.2 (C.wf _ _ _ _ k1Impl).1
    obtain ⟨x₂, lamSubmodule, k3, c3Impl⟩ := existsExpSym k L.1 L.2 (C.wf _ _ _ _ k1Impl).2.1
    obtain ⟨u', k4, -, ofNatCond⟩ := invEqOfMulEqOneRightEq k2Impl L.1
    have := C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ k4 k1Impl) k3
    rw [show (σ.symm.trans ((σ.trans τ).trans σ.symm)).trans σ = τ from RingEquiv.ext fun x => by simp] at this
    exact ⟨_, _, _, this, expSym_2 (expSym_8 (expSym_2 c3Impl (isSymmInProof c2)) (expSym_8 c1 expSym_3)) (by rwa [one_mul])⟩
  · rintro _ ⟨a, m, rfl⟩
    have cjImpl := (r.distIdentity_6 _).2 (f.imp (fs τ) fun e => commuteInProof_24 (commuteInProof_24 h e) (commuteInProof_17 h)) a m
    refine factorialMat A (submoduleMatrix_135 A P le f) L ((lv a).2 (SL m)) (aIdentity_111.2 fun Θ z z' w k1Impl c1 t1 => ?_)
    obtain ⟨b, e⟩ := (Ψ.trans Θ).surjective (Ψ a)
    have bL : Ψ b ∈ W.subringInProof M := (t1.lv M L _).1.1 (e.symm ▸ (lv a).2 (SL m) : (Ψ.trans Θ) b ∈ _)
    refine (congrArg (Ψ.trans Θ) (A.ext' ∅ fun x z z' _ e1 e2 => ?_)).trans e
    obtain ⟨x₁, u₁, k2Impl, c2⟩ := existsExpSym k L.1 L.2 e1.1
    obtain ⟨x₂, w₁, k3, c3Impl⟩ := existsExpSym k1Impl L.1 L.2 (C.wf _ _ _ _ k2Impl).2.1
    obtain ⟨u', k4, ofNatCond, -⟩ := invEqOfMulEqOneRightEq k L.1
    obtain ⟨x₃, lamSubmodule, k5, ofNatCond_2⟩ := existsExpSym k4 L.1 L.2 (C.wf _ _ _ _ k3).2.1
    obtain ⟨u₃, k6, dvdRflAlg, -⟩ := invEqOfMulEqOneRightEq k5 L.1
    have f1 := (t1.lv M L _).2 bL _ _ _ _ k3 c3Impl ((t.lv M L b).2 ((lv b).1 bL) _ _ _ _ k2Impl c2 e2)
    have f2 := (t.lv M L a).2 (SL m) _ _ _ _ k6 (expSym_25 dvdRflAlg (expSym_2 (expSym_8 ofNatCond_2 expSym_3) ofNatCond)) (cjImpl _ _ _ _
      (C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ k2Impl k3) k5) (expSym_2 (expSym_8 ofNatCond_2 (expSym_8 (expSym_2 c3Impl c1) c2)) (by rwa [one_mul])) e1)
    rw [← e] at f2
    simpa using f2.toPIdentity f1
theorem subringInProof_298 (r : W.subringInProof_54 v.V M j S) {γ : memPts D.n} (m : γ ∈ D.subMembership 3) : W.subringInProof_54 v.V M j (W.pS (isAlgebraicIff γ.1) S) :=
  let ⟨_, _, _, k, t⟩ := existsReflToRingEquiv A m; subringToRingHom A P r (fun _ _ => Iff.rfl) k t
theorem subringInProof_327 (r : W.subringInProof_54 v.V M j S) (j') : W.subringInProof_54 v.V M j (S ⊔ W.S j') := A.subringIdentity_12 r.le j' ▸ subringInProof_284 A P r _ (A.detDistinct_2 botLtIdentity (A.valueNeZero_12 j))
theorem subringInProof_277 (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (glue : LocMeasureCondition_3) (matrixEqExp : PtsCardCarrierCondition) (k : DenEqvCondition D D d α) (h : CsImpl W j j' α S) (r : W.subringInProof_54 v.V M j S)
    (e : M' * d ^ 2 ∣ M) (r' : W.subringInProof_54 v.V M' j' S') : W.subringInProof_54 v.V M j (S ⊔ W.pS α S') := by
  obtain ⟨le, n1, n2Impl, toNNRealSubmodule⟩ := existsIsNoetherianRingIsIntegrally (α := α) A mvPolynomialEval_4 r'
  obtain ⟨L, SL, g, continuousLinearMapProj_3, g0Impl, gi, genIdentity⟩ := r'.idealMembership_2
  have lv : ∀ {a}, a ∈ W.subringInProof M' → W.π α a ∈ W.subringInProof M := fun m => subringBound_3 e (A.subringMembership_16 k m)
  have isIntegrallyClosedMvPolynomial : ∀ {T U : Subring W.F} {a}, W.pS α T ≤ U → a ∈ W.toSubringIff (T ⊔ coeffEqSupport W.F v.V.toSubring) → W.π α a ∈ W.toSubringIff (U ⊔ coeffEqSupport W.F v.V.toSubring) :=
    fun {T U _} q => isIntegralSubringMem (W.π α : W.F →+* W.F) (sup_le (α := Subring W.F) (c := (W.toSubringIff _).comap _)
      (fun a m => sBound_4 (le_sup_left (a := U) (q ⟨a, m, rfl⟩)))
      (powLeAdd_2 fun c m => Subring.mem_comap.2 (sBound_4 (le_sup_right (a := U) (((W.π α).commutes c).symm ▸ supportedMembership m : W.π α _ ∈ _)))))
  have idealIdentity : ∀ a ∈ S', ∃ n, W.π α g ^ (n + 1) * W.π α a ∈ W.toSubringIff (S ⊔ coeffEqSupport W.F v.V.toSubring) := fun a m =>
    (genIdentity a m).imp fun n f => by rw [← map_pow, ← map_mul]; exact isIntegrallyClosedMvPolynomial h.1 (sBoundIsIntegralLe A.sBoundLeSupRightLe f)
  have g1 := (map_ne_zero (W.π α)).2 g0Impl
  refine subringInProof_293 A P r le_sup_left (glue _ _ _ _ h.1 le n1 n2Impl (inclusionEtale_2 A mvPolynomialEval_4 aevalEqPolynomial k h r) toNNRealSubmodule).1 (submoduleEqPow_2 r.idealMembership_2 le_sup_left
    (sup_le r.idealMembership_2.2.1 (by rintro _ ⟨a, m, rfl⟩; exact lv (SL m))) (lv continuousLinearMapProj_3) g1 ?_ (map_inv₀ (W.π α) g ▸ isIntegrallyClosedMvPolynomial le_sup_right gi)
    fun U q i => sup_le ((le_sup_left.trans sBound_4).trans q) ?_) fun σ f q => sup_le q ?_
  · obtain ⟨n, f⟩ := idealIdentity 1 (one_mem _)
    rw [map_one, mul_one] at f
    exact isIntegralIff_4.2 (.of_pow n.succ_pos (isIntegralIff_4.1 f))
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, f⟩ := idealIdentity a m
    have := mul_mem (pow_mem i (n + 1)) (q f)
    rwa [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ g1)] at this
  · rintro _ ⟨a, m, rfl⟩
    refine finiteToSetEqTopIff A r.idealMembership_2.1 (lv (SL m)) fun y y' u z k1Impl c ev => ?_
    obtain ⟨u', k2Impl, -, c'⟩ := existsExpSym_4 matrixEqExp k k1Impl e L r.idealMembership_2.1.1 c
    exact (A.pull d α k y' (C.wf _ _ _ _ k1Impl).2.1 a _).2 ((r'.distIdentity_6 σ).2 (f.imp_left fun f c n => f c (le_sup_right (a := S)
      ⟨_, n, (W.π α).commutes c⟩)) a m _ _ _ _ k2Impl c' ((A.pull d α k y ev.1 a z).1 ev))
theorem subringLeToSubring_5 [Fact p.Prime] (matrixEqExp : PtsCardCarrierCondition) (reg : IsOfFinAddOrderLinearIndependent) (commuteIff : SubmoduleMatrixSubringCondition) (subMembership : SubringSubCondition) (k : DenEqvCondition D D d α) (c : M.Coprime p) (e : 3 * d ^ 2 ∣ M) :
    ∃ S, W.subringInProof_54 v.V M j S ∧ CsImpl W j j' α S ∧ S ≤ W.toSubringIff (W.S j ⊔ W.pS α (W.S j') ⊔ coeffEqSupport W.F v.V.toSubring) := by
  classical
  have L : PrimesPminLogPminData M := ⟨Nat.pos_of_ne_zero fun z => P.pr.1.one_lt.ne' (by simpa [z] using c), (dvd_mul_right _ _).trans e⟩
  have hi := P.iso d (c.coprime_dvd_left (((dvd_pow_self d two_ne_zero).mul_left 3).trans e))
  obtain ⟨q1Impl, q2Impl, q3Impl, -, q4Impl⟩ := ((reg D C s K W l H N A j j').2.2 d α k).2 _ hi
  have w : ∀ σ, commuteInProof v.V σ → (∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ subringPadicAlgCl W M σ) ∧ ∀ a b, W.c j j' α a b ∈ subringPadicAlgCl W M σ := fun σ h =>
    ⟨fun l => aIdentity_111.2 fun Ψ y y' u k1Impl c1 t => let ⟨_, k2Impl, c2, _⟩ := existsExpSym_4 matrixEqExp k k1Impl e valuationSubringLePow L.1 c1; t.hk d α α _ _ _ k k k2Impl c2 _ l,
    fun a b => finiteToSetEqTopIff A L (subringBound_3 e (q1Impl a b).2.1) fun y y' u z k1Impl c1 => let ⟨_, k2Impl, c2, _⟩ := existsExpSym_4 matrixEqExp k k1Impl e valuationSubringLePow L.1 c1
      (commuteIff D C s K W l H N A j j' σ d α α y y' u _ (submoduleMatrix_103 A P h) k k1Impl k2Impl c2).2.1 a b z⟩
  have un := (isUnit_iff_isUnit_det _).1 (A.hk j j' d α k).1.lie.1
  let x : Bool × Fin s.N × Fin s.N → W.F := fun t => (bif t.1 then (W.c j j' α)⁻¹ else W.c j j' α) t.2.1 t.2.2
  have ofRealMulVec : ∀ σ, commuteInProof v.V σ → ∀ t, x t ∈ subringPadicAlgCl W M σ := by
    rintro σ h ⟨_ | _, a, b⟩
    · exact (w σ h).2 a b
    refine aIdentity_111.2 fun Ψ y y' u k1Impl c1 t => ?_
    have f : Ψ.toRingHom.mapMatrix (W.c j j' α) = W.c j j' α := Matrix.ext fun a b => aIdentity_111.1 ((w σ h).2 a b) Ψ y y' u k1Impl c1 t
    have := congrArg Ψ.toRingHom.mapMatrix (nonsing_inv_mul _ un)
    rw [map_mul, map_one, f] at this
    exact (congrFun (congrFun (inv_eq_left_inv this) a) b).symm
  choose n hn using fun t => q4Impl (x t) (by rcases t with ⟨_ | _, a, b⟩; exacts [(q1Impl a b).2, (q1Impl a b).1])
  have CharZeroGeneralTypeCondition : W.S j ⊔ W.B v.V.toSubring M (W.i j) ≤ W.subringInProof M := sup_le (A.subringBound_2 L.2) inf_le_left
  have finsuppAntidiagIffDegree : W.S j ⊔ W.B v.V.toSubring (3 * d ^ 2) (W.i j) ≤ W.S j ⊔ W.B v.V.toSubring M (W.i j) :=
    sup_le_sup_left (inf_le_inf_right _ (subringBound_3 e)) _
  obtain ⟨S, r, le, E⟩ := subMembership D C s K W l H N A p v P M j (Finset.univ.image (Sum.elim (fun l => W.ζ α l / W.ζ 1 (W.i j))
    fun t => W.h (W.i j) j' α ^ (n t + 1) * x t)) L c (by
      simp only [Finset.mem_image]
      rintro _ ⟨l | t, -, rfl⟩
      · have := finsuppAntidiagIffDegree (le_sup_right (a := W.S j) ⟨A.subringMembership_28 k _ l, hi.2 α k _ l⟩)
        exact ⟨this, fun σ h => factorialMat A (submoduleMatrix_103 A P h) L (CharZeroGeneralTypeCondition this) ((w σ h).1 l)⟩
      · exact ⟨finsuppAntidiagIffDegree (hn t), fun σ h => factorialMat A (submoduleMatrix_103 A P h) L (CharZeroGeneralTypeCondition (finsuppAntidiagIffDegree (hn t))) (mul_mem (pow_mem (evalBoundInProof_2 (fun a => aIdentity_111.2
          fun _ _ _ _ _ _ t => submoduleMatrixToRingHomEq A (submoduleMatrix_103 A P h) t a) (w σ h).1 _) _) (ofRealMulVec σ h t))⟩)
  have E' := fun t => E _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have m : W.h (W.i j) j' α ∈ S := evalBoundInProof_2 (fun a => r.le (A.setoidBoundLeRflMem a)) (fun l => E' (.inl l)) _
  exact ⟨_, subringInProof_284 A P r m q2Impl, ⟨A.sBound_8 k (A.valueNeZero_12 j) (fun a => sLeSubring m (r.le (A.setoidBoundLeRflMem a))) (sLeSubring m (r.le (A.setoidBound.1 le_rfl).2.1))
    (fun l => sLeSubring m (E' (.inl l))) (subringMembership_10 m), fun a b => ⟨⟨_, E' (.inr (true, a, b))⟩, _, E' (.inr (false, a, b))⟩⟩,
    subringBound m q2Impl (le.trans (sup_le ((le_sup_left.trans le_sup_left).trans sBound_4)
      (inf_le_right.trans (sBoundIsIntegralLe (A.sBoundLeSupRightLe.trans (sup_le_sup_right le_sup_left _)))))) q3Impl.2⟩
omit A P in
theorem regSubMembership (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (glue : LocMeasureCondition_3) (matrixEqExp : PtsCardCarrierCondition) (reg : IsOfFinAddOrderLinearIndependent) (commuteIff : SubmoduleMatrixSubringCondition) (subMembership : SubringSubCondition) : SubringSubMembershipCondition :=
  fun _ _ _ _ _ _ _ _ A _ _ _ P _ => ⟨subringInProof_155 A P, fun _ _ r => ⟨subringInProof_327 A P r, fun _ => subringInProof_298 A P r, fun _ _ _ _ _ => subringToRingHom A P r⟩,
    fun _ _ _ _ k c => ⟨subringLeToSubring_5 A P matrixEqExp reg commuteIff subMembership k c, fun _ h r => ⟨inclusionEtale_2 A mvPolynomialEval_4 aevalEqPolynomial k h r, fun _ _ => subringInProof_277 A P mvPolynomialEval_4 aevalEqPolynomial glue matrixEqExp k h r⟩⟩⟩
end PureShimura.IntegralAffineCharts.submoduleZMod_5
