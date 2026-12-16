import P.SiegelThetaBounds.ThetaMapImages.CondMod
import P.SiegelThetaBounds.ThetaMapImages.SpanBoundSubmodule

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MonoidSymTheory
open Filter Topology SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition SiegelModularVarieties.GaloisOrbitLemmas.I
open SiegelModularVarieties.GaloisOrbitLemmas (SubfieldCountableCondition_3 CardInrIdentityCondition)
open MvPolynomial (eval C X aeval monomial)
variable {G G' : ℕ} {κ d e : Type} [Fintype κ] [Fintype d] [Fintype e]

theorem existsMvPolynomialAeval_2 (dq : SubfieldCountableCondition_3) {A : Type} {Y : Set A} {θ : A → κ → ℂ} {ζ : ℂ} {O : (κ → ℂ) → Prop}
    (im : ∀ x, O x → (∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ Y, eval (θ τ) P = 0) →
      eval x P = 0) → ∃ τ ∈ Y, IdealIndRenameBindData (θ τ) x)
    (cjImpl : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p ∈ Y, ∃ p', F.ClosedConditionDimCondition_2 Y θ σ p p') (c₀ : κ) :
    ∃ 𝓔 : Finset (MvPolynomial (Option κ) ℤ), (∀ τ ∈ Y, θ τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
      aeval (fun o : Option κ => o.elim ζ (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ τ)) f = 0) ∧ ∀ x : κ → ℂ,
      (∀ f ∈ 𝓔, aeval (fun o : Option κ => o.elim ζ x) f = 0) → O x → ∃ τ ∈ Y, θ τ c₀ ≠ 0 ∧ SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ τ = x := by
  let φ : MvPolynomial (Option κ) ℤ →+* MvPolynomial κ ℂ := (aeval fun o => o.elim (C ζ) X : _ →ₐ[ℤ] _).toRingHom
  have e : ∀ x f, aeval (fun o : Option κ => o.elim ζ x) f = eval x (φ f) := fun x =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext' (f := (aeval fun o : Option κ => o.elim ζ x : _ →ₐ[ℤ] ℂ).toRingHom)
      (g := (eval x).comp φ) (RingHom.ext_int _ _) fun o => by cases o <;> simp [φ])
  obtain ⟨𝓔, hE⟩ := IsNoetherian.noetherian (⨅ τ ∈ {τ ∈ Y | θ τ c₀ ≠ 0}, RingHom.ker ((eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ τ)).comp φ))
  replace hE : ∀ f, f ∈ Ideal.span (𝓔 : Set _) ↔ ∀ τ ∈ Y, θ τ c₀ ≠ 0 → eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ τ) (φ f) = 0 := fun f => by
    rw [Ideal.span, hE]; simp
  simp only [e]
  refine ⟨𝓔, fun τ a b f c => (hE f).1 (Ideal.subset_span c) τ a b, fun x hx ho => ?_⟩
  replace hx : ∀ F ∈ φ.range, (∀ τ ∈ Y, θ τ c₀ ≠ 0 → eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ τ) F = 0) → eval x F = 0 := by
    rintro _ ⟨f, rfl⟩ a
    exact (Ideal.span_le (I := RingHom.ker ((eval x).comp φ))).2 hx ((hE f).2 a)
  have minInProof : ∀ c, X c ∈ φ.range := fun c => ⟨X (some c), by simp [φ]⟩
  have xC : ∀ a ∈ Subring.closure {ζ}, C a ∈ φ.range := (Subring.closure_le (t := φ.range.comap C)).2
    (Set.singleton_subset_iff.2 ⟨X none, by simp [φ]⟩)
  have one : x c₀ - 1 = 0 := by simpa using hx _ (sub_mem (minInProof c₀) (one_mem _)) fun τ _ b => by simp [SiegelModularVarieties.F.totalDegreeEqAeval, b]
  obtain ⟨τ, a, s, -, rfl⟩ := im x ho fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ Y θ (Subfield.closure {ζ}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u =>
          cjImpl σ (u ζ (Subfield.subset_closure rfl))) k P h z)
    rintro Q ⟨q1Impl, q2Impl, q3Impl⟩
    have mono : ∀ m, ∃ b ≠ 0, C b ∈ φ.range ∧ C b * monomial m (Q.coeff m) ∈ φ.range := fun m => by
      obtain ⟨u, hu, v, hvImpl, w⟩ := Subfield.mem_closure_iff.1 (q2Impl m)
      obtain rfl | v0 := eq_or_ne v 0
      · exact ⟨1, one_ne_zero, one_mem _, by rw [← w, div_zero, map_zero, mul_zero]; exact zero_mem _⟩
      refine ⟨v, v0, xC v hvImpl, ?_⟩
      rw [MvPolynomial.monomial_eq, ← mul_assoc, ← map_mul, ← w, mul_div_cancel₀ _ v0]
      exact mul_mem (xC u hu) (prod_mem fun i _ => pow_mem (minInProof i) _)
    obtain ⟨b, b0Impl, -, b1Impl⟩ := Finset.sum_induction (s := Q.support) (fun m => monomial m (Q.coeff m))
      (fun F => ∃ b ≠ 0, C b ∈ φ.range ∧ C b * F ∈ φ.range) (fun F G ⟨a, a0, a1, a2⟩ ⟨b, b0Impl, b1Impl, b2Impl⟩ =>
        ⟨a * b, mul_ne_zero a0 b0Impl, by
          rw [map_mul, mul_add, mul_assoc _ _ G, mul_comm (C a) (C b), mul_assoc]
          exact ⟨mul_mem b1Impl a1, add_mem (mul_mem b1Impl a2) (mul_mem a1 b2Impl)⟩⟩)
      ⟨1, one_ne_zero, one_mem _, by rw [mul_zero]; exact zero_mem _⟩ fun m _ => mono m
    rw [← Q.as_sum] at b1Impl
    have := hx _ b1Impl fun τ a _ => by
      rw [map_mul, show SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ τ = (θ τ c₀)⁻¹ • θ τ from funext fun _ => div_eq_inv_mul _ _, InrInlCondition.mvPolynomialIdentity_13 q1Impl,
        q3Impl τ a, mul_zero, mul_zero]
    rw [map_mul, MvPolynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left b0Impl
  replace one : s * θ τ c₀ = 1 := sub_eq_zero.1 one
  exact ⟨τ, a, right_ne_zero_of_mul_eq_one one, funext fun c => by
    rw [SiegelModularVarieties.F.totalDegreeEqAeval, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_left one]; rfl⟩

structure submonoidInProof_5 (Γ : Subgroup (submoduleAddSubmonoid G)) (Y : Set (submoduleInProof_9 G)) (θ : submoduleInProof_9 G → κ → ℂ) : Prop where
  op : IsOpen Y
  analyticAtGtPolynomial : AnalyticOnNhd ℂ θ Y
  ne : ∀ v ∈ Y, θ v ≠ 0
  mv : ∀ γ ∈ Γ, ∀ v ∈ Y, (den γ.1 (sym v)).det ≠ 0 ∧ submoduleInProof_13 γ v ∈ Y ∧ IdealIndRenameBindData (θ v) (θ (submoduleInProof_13 γ v))
  sep : ∀ v ∈ Y, ∀ v' ∈ Y, IdealIndRenameBindData (θ v) (θ v') → ∃ γ ∈ Γ, v' = submoduleInProof_13 γ v
  imm : ∀ v ∈ Y, ∀ (w) (s : ℂ), fderiv ℂ θ v w = s • θ v → w = 0
  pr : ∀ v ∈ Y, ∀ y₀, IdealIndRenameBindData (θ v) y₀ → ∃ K ⊆ Y, IsCompact K ∧
    ∀ᶠ y in 𝓝 y₀, ∀ v' ∈ Y, IdealIndRenameBindData (θ v') y → ∃ γ ∈ Γ, ∃ v'' ∈ K, v' = submoduleInProof_13 γ v''

def subringInProof_3 (Y : Set (submoduleInProof_9 G)) (θ : submoduleInProof_9 G → κ → ℂ) (c₀ : κ) (v : submoduleInProof_9 G) (y : κ → ℂ) : Prop :=
  v ∈ Y ∧ θ v c₀ ≠ 0 ∧ SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ v = y

variable {Γ : Subgroup (submoduleAddSubmonoid G)} {Y : Set (submoduleInProof_9 G)} {θ : submoduleInProof_9 G → κ → ℂ} {c₀ : κ}

omit [Fintype κ] in
theorem subringInProof_3.eq {v y} (h : subringInProof_3 Y θ c₀ v y) : θ v = θ v c₀ • y :=
  funext fun c => h.2.2 ▸ (mul_div_cancel₀ _ h.2.1).symm

theorem submonoidInProof_5.on (U : submonoidInProof_5 Γ Y θ) {v y} (h : v ∈ Y) (e : θ v = θ v c₀ • y) : subringInProof_3 Y θ c₀ v y :=
  have : θ v c₀ ≠ 0 := fun h0 => U.ne v h (by rw [e, h0, zero_smul])
  ⟨h, this, funext fun c => (div_eq_iff this).2 ((congrFun e c).trans (mul_comm _ _))⟩

theorem submonoidInProof_5.subringIffEval (U : submonoidInProof_5 Γ Y θ) {γ v y} (hγ : γ ∈ Γ) (h : v ∈ Y) :
    subringInProof_3 Y θ c₀ (submoduleInProof_13 γ v) y ↔ subringInProof_3 Y θ c₀ v y := by
  obtain ⟨-, a, s, s0, e⟩ := U.mv γ hγ v h
  have : SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (submoduleInProof_13 γ v) = SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ v := funext fun c => by
    simp only [SiegelModularVarieties.F.totalDegreeEqAeval, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ s0]
  simp [subringInProof_3, this, e, a, h, s0]

theorem submonoidInProof_5.statement_eq_proof_type (U : submonoidInProof_5 Γ Y θ) {v v' y} (h : subringInProof_3 Y θ c₀ v y) (h' : subringInProof_3 Y θ c₀ v' y) :
    ∃ γ ∈ Γ, v' = submoduleInProof_13 γ v := U.sep v h.1 v' h'.1 ⟨_, mul_ne_zero h'.2.1 (inv_ne_zero h.2.1), by
  rw [mul_smul, (inv_smul_eq_iff₀ h.2.1).2 h.eq, ← h'.eq]⟩

theorem submonoidInProof_5.lift (U : submonoidInProof_5 Γ Y θ) (ci : AnalyticAtInjectiveCondition) (withReducibleInProof_5 : SubmoduleSubalgebraSubringCondition) {v₀ y₀} (h : subringInProof_3 Y θ c₀ v₀ y₀) :
    ∃ ψ : (κ → ℂ) → submoduleInProof_9 G, AnalyticAt ℂ ψ y₀ ∧ (∀ᶠ v in 𝓝 v₀, ψ (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ v) = v) ∧
      ∀ᶠ y in 𝓝 y₀, (∃ v, subringInProof_3 Y θ c₀ v y) → subringInProof_3 Y θ c₀ (ψ y) y := by
  have a0 := analyticAt_pi_iff.1 (U.analyticAtGtPolynomial v₀ h.1)
  have a1 : AnalyticAt ℂ (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀) v₀ := analyticAt_pi_iff.2 fun c => (a0 c).fun_div (a0 c₀) h.2.1
  obtain ⟨A, hA⟩ := (fderiv ℂ (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀) v₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun w (hw : fderiv ℂ (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀) v₀ w = 0) => U.imm v₀ h.1 w
      (fderiv ℂ (θ · c₀) v₀ w * (θ v₀ c₀)⁻¹) (by
        rw [(((a0 c₀).differentiableAt.hasFDerivAt.smul a1.differentiableAt.hasFDerivAt
          ).congr_of_eventuallyEq (f₁ := θ) (((a0 c₀).continuousAt.eventually_ne h.2.1).mono fun v hvImpl =>
            funext fun c => (mul_div_cancel₀ _ hvImpl).symm)).fderiv, mul_smul, (inv_smul_eq_iff₀ h.2.1).2 h.eq]
        simp [hw, h.2.2]))
  obtain ⟨ψ, p1, k, -⟩ := ci _ (A.toContinuousLinearMap ∘ SiegelModularVarieties.F.totalDegreeEqAeval θ c₀) v₀
    ((A.toContinuousLinearMap.analyticAt _).comp a1) (by
      rw [(A.toContinuousLinearMap.hasFDerivAt.comp v₀ a1.differentiableAt.hasFDerivAt).fderiv]
      exact fun a b e => (LinearMap.congr_fun hA a).symm.trans (e.trans (LinearMap.congr_fun hA b)))
  refine ⟨ψ ∘ A.toContinuousLinearMap, h.2.2 ▸ p1.comp_of_eq (A.toContinuousLinearMap.analyticAt _) rfl, k, ?_⟩
  obtain ⟨K, K1, K2, subgroupInProof_7⟩ := U.pr v₀ h.1 y₀ ⟨_, inv_ne_zero h.2.1, ((inv_smul_eq_iff₀ h.2.1).2 h.eq).symm⟩
  have := K2.eventually_forall_of_forall_eventually (x₀ := y₀) (P := fun y v => subringInProof_3 Y θ c₀ v y →
      subringInProof_3 Y θ c₀ (ψ (A.toContinuousLinearMap y)) y) fun v hvImpl => by
    by_cases h0 : θ v = θ v c₀ • y₀
    · obtain ⟨γ, hγ, rfl⟩ := U.statement_eq_proof_type (U.on (K1 hvImpl) h0) h
      filter_upwards [continuousAt_snd.eventually (((withReducibleInProof_5 G v).2 γ (U.mv γ hγ v
        (K1 hvImpl)).1).1.continuousAt.eventually k)] with z hz o
      replace o := (U.subringIffEval hγ o.1).2 o
      rw [Function.comp_apply, o.2.2] at hz
      exact hz.symm ▸ o
    · have c := (U.analyticAtGtPolynomial v (K1 hvImpl)).continuousAt.comp_of_eq (continuousAt_snd (p := (y₀, v))) rfl
      exact ((c.ne_iff_eventually_ne ((continuousAt_pi.1 c c₀).smul continuousAt_fst)).1 h0).mono
        fun z h1 o => (h1 o.eq).elim
  filter_upwards [subgroupInProof_7, this] with y y1Impl y2
  rintro ⟨v, o⟩
  obtain ⟨γ, hγ, v', m, rfl⟩ := y1Impl v o.1 ⟨_, inv_ne_zero o.2.1, ((inv_smul_eq_iff₀ o.2.1).2 o.eq).symm⟩
  exact y2 _ m ((U.subringIffEval hγ (K1 m)).1 o)

def S2Impl (Y : Set (submoduleInProof_9 G)) (θ : submoduleInProof_9 G → κ → ℂ) (c₀ : κ) (ι : (Bool → submoduleInProof_9 G) → submoduleInProof_9 G') (h : MvPolynomial d ℂ)
    (𝒞 : Set ((d → ℂ) × (e → ℂ))) (u : Bool → κ → e) : Set (inrIdentitySubmodule G' d e) :=
  {p | eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ ∃ v, p.2.1 = ι v ∧ ∀ j, subringInProof_3 Y θ c₀ (v j) (p.2.2 ∘ u j)}

theorem valuationIdentity_6 (U : submonoidInProof_5 Γ Y θ) (c0 : SequenceOfBlowupsCondition.addSubgroupToAffine) (ci : AnalyticAtInjectiveCondition) (withReducibleInProof_5 : SubmoduleSubalgebraSubringCondition) {Q : MvPolynomialTotalDegreeCondition_2 d e} {𝒞} (b : MvPolynomialMemEvalIsPrimeData Q 𝒞)
    {h : MvPolynomial d ℂ} {a : ℕ} (hh : Q.h = h ^ (a + 1)) {ι : (Bool → submoduleInProof_9 G) → submoduleInProof_9 G'}
    {π : submoduleInProof_9 G' → Bool → submoduleInProof_9 G} (i1Impl : ∀ v, AnalyticAt ℂ ι v) (i2Impl : Continuous π) (i3Impl : ∀ v, π (ι v) = v)
    (φ : (Bool → Γ) →* submoduleAddSubmonoid G') (hφ : ∀ γ v, (∀ j, v j ∈ Y) → (den (φ γ).1 (sym (ι v))).det ≠ 0 ∧
      submoduleInProof_13 (φ γ) (ι v) = ι fun j => submoduleInProof_13 (γ j) (v j)) {u : Bool → κ → e}
    (hx : ∀ p ∈ 𝒞, eval p.1 h ≠ 0 → ∀ j, ∃ v, subringInProof_3 Y θ c₀ v (p.2 ∘ u j)) :
    MvPolynomialSubgroupMemZeroLocusData h (S2Impl Y θ c₀ ι h 𝒞 u) φ.range ∧ ∀ p ∈ S2Impl Y θ c₀ ι h 𝒞 u, ∀ q ∈ S2Impl Y θ c₀ ι h 𝒞 u,
      q.2.2 = p.2.2 → ∃ γ ∈ φ.range, q.2 = inrIdentity γ p.2 := by
  have h1 : ∀ {w}, eval w h ≠ 0 → eval w Q.h ≠ 0 := fun h0 => by
    rw [hh, map_pow]; exact pow_ne_zero _ h0
  have tr : ∀ p ∈ S2Impl Y θ c₀ ι h 𝒞 u, ∀ q ∈ S2Impl Y θ c₀ ι h 𝒞 u, q.2.2 = p.2.2 →
      ∃ γ ∈ φ.range, q.2 = inrIdentity γ p.2 := by
    rintro p ⟨-, -, v, e1, o⟩ q ⟨-, -, v', e2, o'⟩ e
    choose γ g1 g2 using fun j => U.statement_eq_proof_type (o j) (e ▸ o' j)
    exact ⟨_, ⟨fun j => ⟨γ j, g1 j⟩, rfl⟩, Prod.ext (by
      rw [inrIdentity, e1, (hφ _ v fun j => (o j).1).2, e2, funext g2]) e⟩
  refine ⟨⟨fun h0 => Q.ne (by simp [hh, h0]), ?_, ?_, fun w₀ h0 => ?_, ?_⟩, tr⟩
  · rintro p ⟨a, -, v, e, o⟩
    exact ⟨a, by rintro _ ⟨γ, rfl⟩; exact e ▸ (hφ γ v fun j => (o j).1).1⟩
  · rintro _ ⟨γ, rfl⟩ p ⟨a, b, v, e, o⟩
    exact ⟨a, b, _, (congrArg (submoduleInProof_13 _) e).trans (hφ γ v fun j => (o j).1).2,
      fun j => (U.subringIffEval (γ j).2 (o j).1).2 (o j)⟩
  · obtain ⟨F, -, hF⟩ := mvPolynomialLeFinrank Q (fun k => Finset.le_sup (f := fun k => (Q.P k).natDegree)
      (Finset.mem_univ k)) w₀
    have fin : {s | (w₀, s) ∈ 𝒞}.Finite := F.finite_toSet.subset fun s h => hF (h1 h0) s (b.root _ h)
    have : ∀ s, (w₀, s) ∈ 𝒞 → ∃ σ : (d → ℂ) → ZModTailDistSigData G' e, (∀ᶠ w in 𝓝 w₀, AnalyticAt ℂ σ w ∧
        (w, σ w) ∈ S2Impl Y θ c₀ ι h 𝒞 u) ∧ ∀ᶠ q in 𝓝 (w₀, s), q ∈ 𝒞 → q.2 = (σ q.1).2 := fun s hs => by
      obtain ⟨y, y1Impl, y2, hRLeY⟩ := b.existsDifferentiableOnEval c0 hs (h1 h0)
      choose v o using hx _ hs h0
      choose ψ p1 _ p2 using fun j => U.lift ci withReducibleInProof_5 (o j)
      obtain rfl : s = y w₀ := y2.self_of_nhds hs
      have x1 : ∀ j, AnalyticAt ℂ (fun w => y w ∘ u j) w₀ := fun j =>
        analyticAt_pi_iff.2 fun c => analyticAt_pi_iff.1 y1Impl _
      refine ⟨fun w => (ι fun j => ψ j (y w ∘ u j), y w), ?_, y2⟩
      filter_upwards [(((i1Impl _).comp (f := fun w j => ψ j (y w ∘ u j)) (analyticAt_pi_iff.2 fun j =>
        (p1 j).comp_of_eq (x1 j) rfl)).prod y1Impl).eventually_analyticAt,
        (MvPolynomial.continuous_eval h).continuousAt.eventually_ne h0, hRLeY,
        eventually_all.2 fun j => (x1 j).continuousAt.eventually (p2 j)] with w a1 a2 a3 a4Impl
      exact ⟨a1, a2, a3, _, rfl, fun j => a4Impl j (hx _ a3 a2 j)⟩
    choose! σ s1 s2 using this
    obtain ⟨K, K1, K2⟩ := b.valuationLePow w₀
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 ((fin.eventually_all.2 s1).and (K2.and
      (K1.eventually_forall_of_forall_eventually (P := fun w t => (w, t) ∈ 𝒞 →
        ∃ s, (w₀, s) ∈ 𝒞 ∧ t = (σ s w).2) fun s _ => by
        by_cases hs : (w₀, s) ∈ 𝒞
        · exact (s2 s hs).mono fun q h1 h2 => ⟨s, hs, h1 h2⟩
        · exact mem_of_superset (b.cl.isOpen_compl.mem_nhds hs) fun q h1 h2 => (h1 h2).elim)))
    refine ⟨r, hr, _, fin.image σ, Set.forall_mem_image.2 fun s hs => ⟨fun w hw => ((H w hw).1 s hs).1,
      fun w hw => ((H w hw).1 s hs).2⟩, fun p hp hw => ?_⟩
    obtain ⟨a1, a2, a3⟩ := H _ hw
    obtain ⟨s, a4Impl, ackBound_2⟩ := a3 _ (a2 _ hp.2.1) hp.2.1
    exact (tr _ (a1 s a4Impl).2 p hp ackBound_2).imp fun γ h => ⟨h.1, _, ⟨s, a4Impl, rfl⟩, h.2⟩
  · rintro p ⟨a, -, v, e1, o⟩
    obtain ⟨W, w1Impl, w2Impl⟩ := b.inj c0 (p.1, p.2.2) (h1 a)
    choose ψ _ p1 _ using fun j => U.lift ci withReducibleInProof_5 (o j)
    refine ⟨_, (((by fun_prop : Continuous fun q : inrIdentitySubmodule G' d e => (q.1, q.2.2)).tendsto p).eventually w1Impl).and
      (eventually_all.2 fun j => ((by fun_prop : Continuous fun q : inrIdentitySubmodule G' d e => π q.2.1 j).tendsto' p _
        (by rw [e1, i3Impl])).eventually (p1 j)), ?_⟩
    rintro q ⟨⟨-, b1Impl, x, e2, oneMemPow⟩, b2Impl, b3Impl⟩ q' ⟨⟨-, c1, x', e3Impl, powBoundInProof⟩, c2, c3Impl⟩ e
    have : q.2.2 = q'.2.2 := (Prod.ext_iff.1 (w2Impl ⟨b2Impl, b1Impl⟩ ⟨c2, c1⟩ e)).2
    simp only [e2, e3Impl, i3Impl, (oneMemPow _).2.2, (powBoundInProof _).2.2, this] at b3Impl c3Impl
    exact Prod.ext e (Prod.ext (by rw [e2, e3Impl, ← funext b3Impl, ← funext c3Impl]) this)

theorem aevalEqRange (c2 : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition) (withReducibleInProof_5 : SubmoduleSubalgebraSubringCondition) {h : MvPolynomial d ℂ} {S : Set (inrIdentitySubmodule G d e)} (c : MvPolynomialSubgroupMemZeroLocusData h S Γ)
    (tr : ∀ p ∈ S, ∀ q ∈ S, q.2.2 = p.2.2 → ∃ γ ∈ Γ, q.2 = inrIdentity γ p.2) {R : Type} [Monoid R] [Fintype R]
    (f : submoduleAddSubmonoid G →* R) {N : ℕ} (hF : ∀ w, ∃ F : Finset (e → ℂ), F.card ≤ N ∧ ∀ q, (w, q) ∈ S → q.2 ∈ F) {p}
    (hp : p ∈ S) : ∃ Γ₁ ≤ Γ ⊓ f.ker, MvPolynomialSubgroupMemZeroLocusData h (connectedComponentIn S p) Γ₁ ∧
      CardInrIdentityCondition (N * Fintype.card R : ℕ) (connectedComponentIn S p) Γ₁ := by
  classical
  have k : ∀ q ∈ S, ∀ a ∈ Γ, ∀ b ∈ Γ, f a = f b → ∃ γ ∈ Γ ⊓ f.ker, inrIdentity a q.2 = inrIdentity γ (inrIdentity b q.2) :=
    fun q hq a ha b hb e => ⟨a * b⁻¹, Subgroup.mem_inf.2 ⟨Γ.mul_mem ha (Γ.inv_mem hb), by
      rw [MonoidHom.mem_ker, map_mul, e, ← map_mul, mul_inv_cancel, map_one]⟩, Prod.ext
      ((congrArg (submoduleInProof_13 · q.2.1) (inv_mul_cancel_right a b)).symm.trans
        (((withReducibleInProof_5 G _).2 b ((c.mem q hq).2 b hb)).2.2.2 _).2) rfl⟩
  choose! t t1 t2 using fun a (h : a ∈ f '' Γ) => h
  obtain ⟨Γ₁, g1, g2, continuousLinearMapInProof⟩ := submoduleMembership_2 c2 withReducibleInProof_5 (Γ := Γ ⊓ f.ker) ⟨c.ne, fun q hq => ⟨(c.mem q hq).1, fun γ hγ =>
    (c.mem q hq).2 γ hγ.1⟩, fun γ hγ => c.intermediateFieldAlgebraicNumbers γ hγ.1, fun w hw => by
      obtain ⟨r, hr, 𝓑, b1Impl, b2Impl, b3Impl⟩ := c.loc w hw
      refine ⟨r, hr, _, (f '' Γ).toFinite.image2 (fun a σ w => inrIdentity (t a) (σ w)) b1Impl,
        Set.forall_mem_image2.2 fun a ha σ hσ => ⟨fun x hx => ((((withReducibleInProof_5 G _).2 _ ((c.mem _ ((b2Impl σ hσ).2 x hx)).2 _
          (t1 a ha))).1.comp_of_eq (analyticAt_fst.comp ((b2Impl σ hσ).1 x hx)) rfl).prod
          (analyticAt_snd.comp ((b2Impl σ hσ).1 x hx))), fun x hx => c.intermediateFieldAlgebraicNumbers _ (t1 a ha) _ ((b2Impl σ hσ).2 x hx)⟩,
        fun q hq hx => ?_⟩
      obtain ⟨γ, hγ, σ, hσ, e⟩ := b3Impl q hq hx
      exact (k _ ((b2Impl σ hσ).2 _ hx) γ hγ _ (t1 _ ⟨γ, hγ, rfl⟩) (t2 _ ⟨γ, hγ, rfl⟩).symm).imp fun δ h =>
        ⟨h.1, _, ⟨_, ⟨γ, hγ, rfl⟩, σ, hσ, rfl⟩, e.trans h.2⟩, c.inj⟩ hp
  refine ⟨Γ₁, g1, g2, fun w => ?_⟩
  obtain ⟨F, f1, f2⟩ := hF w
  have sub := connectedComponentIn_subset S p
  generalize connectedComponentIn S p = 𝒞 at sub continuousLinearMapInProof
  choose! o epImpl using fun s (h : ∃ v, (w, v, s) ∈ S) => h
  choose! δ d1 d2 using fun q (hq : (w, q) ∈ S) => tr _ (epImpl q.2 ⟨q.1, hq⟩) _ hq rfl
  choose! x x1 x2Impl using fun l (h : ∃ q, (w, q) ∈ 𝒞 ∧ (q.2, f (δ q)) = l) => h
  refine ⟨((F ×ˢ Finset.univ).filter fun l => ∃ q, (w, q) ∈ 𝒞 ∧ (q.2, f (δ q)) = l).image x, Nat.cast_le.2
    (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ((Finset.card_product _ _).trans_le
      (Nat.mul_le_mul_right _ f1)))), Finset.forall_mem_image.2 fun l hl => x1 l (Finset.mem_filter.1 hl).2,
    fun q hq => ?_⟩
  have m := x1 _ ⟨q, hq, rfl⟩
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (x2Impl _ ⟨q, hq, rfl⟩)
  obtain ⟨γ, hγ, e⟩ := k _ (epImpl q.2 ⟨q.1, sub hq⟩) _ (d1 _ (sub m)) _ (d1 q (sub hq)) e2
  have e3Impl := d2 _ (sub m)
  rw [show (x (q.2, f (δ q))).2 = q.2 from e1, e, ← d2 q (sub hq)] at e3Impl
  exact ⟨γ, continuousLinearMapInProof γ hγ _ hq (e3Impl ▸ m), Finset.mem_image.2 ⟨_, Finset.mem_filter.2
    ⟨Finset.mk_mem_product (f2 q (sub hq)) (Finset.mem_univ _), q, hq, rfl⟩, e3Impl⟩⟩

end OptimalSubvarieties.MonoidSymTheory
