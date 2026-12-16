import P.EllipticTranscendence.NonstandardPointCounting.AnalyticAtBase

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.F.CexpContinuousConstAddTheory

noncomputable section

open Filter Topology

theorem tendstoInProof_14 {α E : Type} [TopologicalSpace α] [TopologicalSpace E] {g : α → E}
    {a : α} {x : E} {Z : Set E} (hc : ContinuousAt g a) (ha : g a = x)
    (hZImpl : ∀ᶠ y in 𝓝 a, g y ∈ Z) : Tendsto g (𝓝 a) (𝓝[Z] x) := by
  subst ha
  exact tendsto_nhdsWithin_iff.2 ⟨hc.tendsto, hZImpl⟩

theorem argCondition {N ℓ : ℕ} {S₁ S₂ S₃ : SequenceOfBlowups_2 N ℓ} (h₁ : ArgCondition_2 S₁ S₂) (h₂ : ArgCondition_2 S₂ S₃) :
    ArgCondition_2 S₁ S₃ := fun m => (h₁ m).trans (h₂ m)

theorem baseInProof_14 {N ℓ : ℕ} {T : ℕ → ℝ} {S S' : SequenceOfBlowups_2 N ℓ} (h : Base T S) (hs : ArgCondition_2 S' S) :
    Base T S' := by
  obtain ⟨η, hη, h⟩ := h
  exact ⟨η, hη, subringInProof_58 h hs⟩

theorem subringInProof_416 {N ℓ s : ℕ} {T : ℕ → ℝ} {S S' : SequenceOfBlowups_2 N ℓ} {π : IdealIndRenameBindData ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ} (h : AnalyticAtSubringCondition T S s π A P)
    (hs : ArgCondition_2 S' S) : AnalyticAtSubringCondition T S' s π A P :=
  ⟨h.1, fun C => subringInProof_58 (h.2.1 C) hs, fun j =>
    ⟨(h.2.2 j).1, (h.2.2 j).2.1, (h.2.2 j).2.2.1, subringInProof_58 (h.2.2 j).2.2.2 hs⟩⟩

theorem xMembership_33 {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T filterInProof_5 atTop) {S : SequenceOfBlowups_2 N ℓ}
    (h : ContainsSpecialLinearImpl T S) : ∃ m, ∃ x, x ∈ S m := by
  obtain ⟨η, -, hb⟩ := h
  obtain ⟨m, hm, h1⟩ := (hb.and (hT.eventually_ge_atTop 1)).exists
  have h0 : (0 : ℝ) < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have hc : 0 < (S m).card := by exact_mod_cast (lt_of_lt_of_le h0 hm)
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hc
  exact ⟨m, x, hx⟩

def evalIff_9 (ℓ : ℕ) : IdealIndRenameBindData ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ j => j.elim0
  κ := fun j => j.elim0
  algebraMapDistinct_2 := fun _ j => j.elim0
  tendstoGtLam_3 := tendsto_const_nhds

theorem towerConstants_15 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T filterInProof_5 atTop) (S : SequenceOfBlowups_2 N ℓ) :
    TowerConstantsImpl T S 0 := by
  refine ⟨evalIff_9 ℓ, LinearEquiv.refl ℂ _, fun j => j.elim0, Nat.zero_le _, ?_, fun j => j.elim0⟩
  intro C
  filter_upwards [hT.eventually_ge_atTop 1] with m hm x _
  have h0 : (evalIff_9 ℓ).isUnitIffEval m x.2 = 0 := funext fun j => j.elim0
  rw [h0, norm_zero]
  exact Real.rpow_nonneg (by linarith) _

theorem argConditionGt {N ℓ : ℕ} (finSumFinEquivInProof_10 : TendstoFilterCondition_6) (finSumFinEquivInProof_4 : TendstoFilterCondition_7) (T : ℕ → ℝ) (hT : Tendsto T filterInProof_5 atTop)
    (S : SequenceOfBlowups_2 N ℓ) : ArgCondition_3 T S (fun _ _ => (0 : ℂ)) := by
  have h := finSumFinEquivInProof_10 N ℓ T hT S (fun _ => 0) _ (finSumFinEquivInProof_4 N ℓ T hT S).1
  simpa using h

theorem sumGt_39 {N ℓ : ℕ} (carrierInProof_30 : TendstoFilterCondition_3) (finSumFinEquivInProof_10 : TendstoFilterCondition_6) (finSumFinEquivInProof_4 : TendstoFilterCondition_7) (T : ℕ → ℝ)
    (hT : Tendsto T filterInProof_5 atTop) (S : SequenceOfBlowups_2 N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, ArgCondition_3 T S (g i)) :
    ArgCondition_3 T S (fun m x => ∑ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using argConditionGt finSumFinEquivInProof_10 finSumFinEquivInProof_4 T hT S
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := carrierInProof_30 N ℓ T hT S _ _ h1 h2
    simpa [Finset.sum_insert hb] using h3

theorem prodGt_47 {N ℓ : ℕ} (finSumFinEquivInProof_11 : TendstoFilterCondition_4) (finSumFinEquivInProof_4 : TendstoFilterCondition_7) (T : ℕ → ℝ)
    (hT : Tendsto T filterInProof_5 atTop) (S : SequenceOfBlowups_2 N ℓ) {ι : Type} (s : Finset ι)
    (g : ι → ℕ → X N ℓ → ℂ) (hg : ∀ i ∈ s, ArgCondition_3 T S (g i)) :
    ArgCondition_3 T S (fun m x => ∏ i ∈ s, g i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (finSumFinEquivInProof_4 N ℓ T hT S).1
  | insert b s hb ih =>
    have h1 := hg b (Finset.mem_insert_self b s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h3 := finSumFinEquivInProof_11 N ℓ T hT S _ _ h1 h2
    simpa [Finset.prod_insert hb] using h3

theorem matrixGt_75 {N ℓ : ℕ} (carrierInProof_30 : TendstoFilterCondition_3) (finSumFinEquivInProof_11 : TendstoFilterCondition_4) (finSumFinEquivInProof_10 : TendstoFilterCondition_6) (finSumFinEquivInProof_4 : TendstoFilterCondition_7) (T : ℕ → ℝ)
    (hT : Tendsto T filterInProof_5 atTop) (S : SequenceOfBlowups_2 N ℓ) {n : Type} [Fintype n] [DecidableEq n]
    (PrimrecConstCondition : n → n → ℕ → X N ℓ → ℂ) (hM : ∀ a b, ArgCondition_3 T S (PrimrecConstCondition a b)) :
    ArgCondition_3 T S (fun m x => (Matrix.of fun a b => PrimrecConstCondition a b m x).det) := by
  have key : (fun m x => (Matrix.of fun a b => PrimrecConstCondition a b m x).det) =
      fun m x => ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
        (fun (σ : Equiv.Perm n) (m : ℕ) (x : X N ℓ) =>
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i ∈ Finset.univ, PrimrecConstCondition (σ i) i m x) σ m x := by
    funext m x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [key]
  refine sumGt_39 carrierInProof_30 finSumFinEquivInProof_10 finSumFinEquivInProof_4 T hT S _ _ fun σ _ => ?_
  exact finSumFinEquivInProof_10 N ℓ T hT S (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) _
    (prodGt_47 finSumFinEquivInProof_11 finSumFinEquivInProof_4 T hT S Finset.univ (fun i => PrimrecConstCondition (σ i) i) fun i _ => hM _ _)

theorem analyticAtInProof_39 {ℓ : ℕ} (κ : Fin ℓ → ℂ) (subalgebraInProof_4 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) subalgebraInProof_4 := by
  have h := (∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)).analyticAt subalgebraInProof_4
  have e : (fun E : Fin ℓ → ℂ => ∑ i, κ i * E i) =
      ⇑(∑ i, κ i • (ContinuousLinearMap.proj i : (Fin ℓ → ℂ) →L[ℂ] ℂ)) := by
    funext E
    rw [sum_apply]
    rfl
  rw [e]
  exact h

theorem sumGt_54 {ℓ : ℕ} (a : ℂ) (κ : Fin ℓ → ℂ) (subalgebraInProof_4 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (fun E : Fin ℓ → ℂ => a * eeImpl (∑ i, κ i * E i)) subalgebraInProof_4 := by
  have he : AnalyticAt ℂ (fun E : Fin ℓ → ℂ =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ i, κ i * E i)) subalgebraInProof_4 :=
    (analyticAt_const.mul (analyticAtInProof_39 κ subalgebraInProof_4)).cexp'
  exact analyticAt_const.mul he

theorem analyticAtInProof_19 {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) (subalgebraInProof_4 : Fin ℓ → ℂ) :
    AnalyticAt ℂ (π.isUnitIffEval m) subalgebraInProof_4 :=
  analyticAt_pi_iff.2 fun j => sumGt_54 (π.c m j) (fun i => ((π.κ j i : ℚ) : ℂ)) subalgebraInProof_4

theorem analyticAtGtArg {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (π.arg m) y := by
  have h1 : AnalyticAt ℂ (fun z : X N ℓ => π.isUnitIffEval m z.2) y :=
    (analyticAtInProof_19 π m y.2).comp analyticAt_snd
  have h2 : AnalyticAt ℂ (fun z : X N ℓ => (π.isUnitIffEval m z.2, z.1)) y := h1.prod analyticAt_fst
  exact (analyticAt_const (v := π.lam m)).prod h2

theorem continuousAtMatrixFderiv {N ℓ s : ℕ} (π : IdealIndRenameBindData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) : ContinuousAt (matrixFderiv π A P m) x := by
  have hdimLe_2 : ∀ j, AnalyticAt ℂ (argInProof_3 π P m j) x := fun j => (hP j).comp (analyticAtGtArg π m x)
  have hc : ∀ j k : Fin s, ContinuousAt (fun z => fderiv ℂ (argInProof_3 π P m j) z (argInProof_5 A k)) x :=
    fun j k => (hdimLe_2 j).fderiv.continuousAt.clm_apply continuousAt_const
  have hdetImpl : Continuous (fun B : Matrix (Fin s) (Fin s) ℂ => B.det) := continuous_id.matrix_det
  have hM : ContinuousAt
      (fun z => Matrix.of fun j k : Fin s => fderiv ℂ (argInProof_3 π P m j) z (argInProof_5 A k)) x := by
    exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => hc j k
  exact hdetImpl.continuousAt.comp hM


def subalgebraInProof_8 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M r : ℕ}
    (L : Fin r → E →L[ℂ] ℂ) (Ψ : (Fin M → ℂ) → E) : (Fin M → ℂ) → (Fin r → ℂ) :=
  fun y => ContinuousLinearMap.pi L (Ψ y)

theorem analyticAtEqAdd_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (subfieldInvFun : AnalyticAtMatrixCondition) {M r : ℕ} (Z : Set E) (x : E) (Ψ : (Fin M → ℂ) → E)
    (hΨ : AnalyticAt ℂ Ψ 0) (hXIdentity_4 : Ψ 0 = x) (hinj : Function.Injective (fderiv ℂ Ψ 0))
    (hZImpl : ∀ᶠ y in 𝓝 0, Ψ y ∈ Z) (MatrixSuccCondition : E → ℂ) (hJcImpl : ContinuousAt MatrixSuccCondition x) (hJx : MatrixSuccCondition x ≠ 0)
    (L : Fin r → E →L[ℂ] ℂ) (D : Fin r → Fin M → E → ℂ)
    (hD : ∀ c j, ∀ᶠ y in 𝓝 0,
      L c (fderiv ℂ Ψ y (Pi.single j 1)) * MatrixSuccCondition (Ψ y) = D c j (Ψ y)) :
    (∃ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), q ≤ r ∧
        (Matrix.of fun a b => D (I a) (J b) x).det = 0 ∧
        ∃ᶠ z in 𝓝[Z] x, (Matrix.of fun a b => D (I a) (J b) z).det ≠ 0) ∨
    (∃ γ : ℂ → E, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧ deriv γ 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, γ u ∈ Z ∧ ∀ c, L c (γ u) = L c x) ∨
    (M ≤ r ∧ (r ≤ M → ∃ Θ : (Fin r → ℂ) → E, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ w in 𝓝 0, Θ w ∈ Z ∧ ∀ c, L c (Θ w) = L c x + w c)) := by
  classical
  have hAnalyticAtEqAnalyticOnNhd : AnalyticAt ℂ (subalgebraInProof_8 L Ψ) 0 := ((ContinuousLinearMap.pi L).analyticAt _).comp hΨ
  have hAevalIdentity_81 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), DifferentiableAt ℂ Ψ y :=
    hΨ.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hentry : ∀ y, DifferentiableAt ℂ Ψ y → ∀ v c,
      fderiv ℂ (subalgebraInProof_8 L Ψ) y v c = L c (fderiv ℂ Ψ y v) := by
    intro y hy v c
    have h1 : HasFDerivAt (subalgebraInProof_8 L Ψ) ((ContinuousLinearMap.pi L).comp (fderiv ℂ Ψ y)) y :=
      (ContinuousLinearMap.pi L).hasFDerivAt.comp y hy.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have hEvalNeZero : ∀ c, subalgebraInProof_8 L Ψ 0 c = L c x := fun c => by rw [← hXIdentity_4]; rfl
  have hmat : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M), ∀ᶠ y in 𝓝 (0 : Fin M → ℂ),
      (Matrix.of fun a b => D (I a) (J b) (Ψ y)).det =
        MatrixSuccCondition (Ψ y) ^ q *
          (Matrix.of fun a b => fderiv ℂ (subalgebraInProof_8 L Ψ) y (Pi.single (J b) 1) (I a)).det := by
    intro q I J
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), ∀ a b,
        L (I a) (fderiv ℂ Ψ y (Pi.single (J b) 1)) * MatrixSuccCondition (Ψ y) = D (I a) (J b) (Ψ y) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => hD _ _
    filter_upwards [h1, hAevalIdentity_81] with y hy distInProof_13
    have h2 : (Matrix.of fun a b => D (I a) (J b) (Ψ y)) =
        MatrixSuccCondition (Ψ y) • (Matrix.of fun a b => fderiv ℂ (subalgebraInProof_8 L Ψ) y (Pi.single (J b) 1) (I a)) := by
      ext a b
      rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul, hentry y distInProof_13,
        ← hy a b, mul_comm]
    rw [h2, Matrix.det_smul, Fintype.card_fin]
  have hT : Tendsto Ψ (𝓝 0) (𝓝[Z] x) := tendstoInProof_14 hΨ.continuousAt hXIdentity_4 hZImpl
  have hJne : ∀ᶠ y in 𝓝 (0 : Fin M → ℂ), MatrixSuccCondition (Ψ y) ≠ 0 := by
    have hc : ContinuousAt (fun y => MatrixSuccCondition (Ψ y)) 0 :=
      ContinuousAt.comp (g := MatrixSuccCondition) (by rw [hXIdentity_4]; exact hJcImpl) hΨ.continuousAt
    exact hc.tendsto.eventually_ne (by rw [hXIdentity_4]; exact hJx)
  by_cases hrank : Module.finrank ℂ (LinearMap.range (fderiv ℂ (subalgebraInProof_8 L Ψ) 0).toLinearMap) < M
  · by_cases hminImpl : ∀ (q : ℕ) (I : Fin q → Fin r) (J : Fin q → Fin M),
        (Matrix.of fun a b => fderiv ℂ (subalgebraInProof_8 L Ψ) 0 (Pi.single (J b) 1) (I a)).det = 0 →
        ∀ᶠ y in 𝓝 0,
          (Matrix.of fun a b => fderiv ℂ (subalgebraInProof_8 L Ψ) y (Pi.single (J b) 1) (I a)).det = 0
    · right; left
      obtain ⟨hValuePos_30, hCardLePow_3, hValueNonneg_24, hPowIdentity_38, hSubalgebraHrank⟩ := subfieldInvFun M r (subalgebraInProof_8 L Ψ) hAnalyticAtEqAnalyticOnNhd hminImpl hrank
      have hAnalyticAtIdentity_19 : AnalyticAt ℂ Ψ (hValuePos_30 0) := by rw [hValueNonneg_24]; exact hΨ
      refine ⟨fun u => Ψ (hValuePos_30 u), hAnalyticAtIdentity_19.comp hCardLePow_3, by simp only [hValueNonneg_24, hXIdentity_4], ?_, ?_⟩
      · have hd : HasDerivAt (Ψ ∘ hValuePos_30) (fderiv ℂ Ψ (hValuePos_30 0) (deriv hValuePos_30 0)) 0 :=
          HasFDerivAt.comp_hasDerivAt (x := (0 : ℂ)) hAnalyticAtIdentity_19.differentiableAt.hasFDerivAt
            hCardLePow_3.differentiableAt.hasDerivAt
        show deriv (Ψ ∘ hValuePos_30) 0 ≠ 0
        rw [hd.deriv, hValueNonneg_24]
        intro h0
        exact hPowIdentity_38 (hinj (h0.trans (map_zero _).symm))
      · have hγt : Tendsto hValuePos_30 (𝓝 0) (𝓝 0) := by
          have := hCardLePow_3.continuousAt.tendsto
          rwa [hValueNonneg_24] at this
        filter_upwards [hγt.eventually hZImpl, hSubalgebraHrank] with u hu1 hu2
        refine ⟨hu1, fun c => ?_⟩
        have h3 := congrFun hu2 c
        rw [hEvalNeZero c] at h3
        exact h3
    · left
      push Not at hminImpl
      obtain ⟨q, I, J, h0, hnot⟩ := hminImpl
      have hq : q ≤ r := by
        by_contra hlt
        push Not at hlt
        obtain ⟨a, a', hNeInProof, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt I (by simpa using hlt)
        refine (Filter.not_eventually.2 hnot) (Filter.Eventually.of_forall fun y => ?_)
        refine Matrix.det_zero_of_row_eq hNeInProof ?_
        funext b
        simp only [Matrix.of_apply, heq]
      refine ⟨q, I, J, hq, ?_, ?_⟩
      · have h1 := (hmat q I J).self_of_nhds
        rw [hXIdentity_4] at h1
        rw [h1, h0, mul_zero]
      · refine Filter.not_eventually.1 fun logHeightLeFinrank => (Filter.not_eventually.2 hnot) ?_
        filter_upwards [hT.eventually logHeightLeFinrank, hmat q I J, hJne] with y h1 h2 h3
        rw [h2] at h1
        exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h3)
  · right; right
    push Not at hrank
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℂ (subalgebraInProof_8 L Ψ) 0).toLinearMap
    rw [Module.finrank_fin_fun] at hrn
    have hkerImpl : LinearMap.ker (fderiv ℂ (subalgebraInProof_8 L Ψ) 0).toLinearMap = ⊥ :=
      Submodule.finrank_eq_zero.1 (by omega)
    have hInjectiveIdentity_27 : Function.Injective (fderiv ℂ (subalgebraInProof_8 L Ψ) 0).toLinearMap :=
      LinearMap.ker_eq_bot.1 hkerImpl
    have hMr : M ≤ r := by
      have := LinearMap.finrank_le_finrank_of_injective hInjectiveIdentity_27
      simpa using this
    refine ⟨hMr, fun hrM => ?_⟩
    have hfr : Module.finrank ℂ (Fin M → ℂ) = Module.finrank ℂ (Fin r → ℂ) := by
      simp only [Module.finrank_fin_fun]; omega
    have hsurj : Function.Surjective (fderiv ℂ (subalgebraInProof_8 L Ψ) 0).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hInjectiveIdentity_27
    let f' : (Fin M → ℂ) ≃L[ℂ] (Fin r → ℂ) :=
      (LinearEquiv.ofBijective (fderiv ℂ (subalgebraInProof_8 L Ψ) 0).toLinearMap
        ⟨hInjectiveIdentity_27, hsurj⟩).toContinuousLinearEquiv
    have hFderivIdentity_4 : (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) = fderiv ℂ (subalgebraInProof_8 L Ψ) 0 := by
      ext v : 1
      rfl
    have hGf : HasFDerivAt (subalgebraInProof_8 L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 := by
      rw [hFderivIdentity_4]; exact hAnalyticAtEqAnalyticOnNhd.differentiableAt.hasFDerivAt
    have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (subalgebraInProof_8 L Ψ) 0 := hAnalyticAtEqAnalyticOnNhd.contDiffAt
    have hn : (⊤ : WithTop ℕ∞) ≠ 0 := ne_of_gt (WithTop.coe_lt_top (0 : ℕ∞))
    have hstrict : HasStrictFDerivAt (subalgebraInProof_8 L Ψ) (f' : (Fin M → ℂ) →L[ℂ] (Fin r → ℂ)) 0 :=
      hcd.hasStrictFDerivAt' hGf hn
    obtain ⟨φ, hAnalyticAtIdentity_2, hConstantCoeffEqZero, hright⟩ : ∃ φ : (Fin r → ℂ) → (Fin M → ℂ),
        AnalyticAt ℂ φ (subalgebraInProof_8 L Ψ 0) ∧ φ (subalgebraInProof_8 L Ψ 0) = 0 ∧
          ∀ᶠ w in 𝓝 (subalgebraInProof_8 L Ψ 0), subalgebraInProof_8 L Ψ (φ w) = w :=
      ⟨hcd.localInverse hGf hn, (hcd.to_localInverse hGf hn).analyticAt,
        hcd.localInverse_apply_image hGf hn, hstrict.eventually_right_inverse⟩
    refine ⟨fun w => Ψ (φ (subalgebraInProof_8 L Ψ 0 + w)), ?_, ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w : Fin r → ℂ => subalgebraInProof_8 L Ψ 0 + w) 0 :=
        analyticAt_const.add analyticAt_id
      have h2 : AnalyticAt ℂ φ (subalgebraInProof_8 L Ψ 0 + 0) := by rw [add_zero]; exact hAnalyticAtIdentity_2
      have h3 : AnalyticAt ℂ Ψ ((fun w => φ (subalgebraInProof_8 L Ψ 0 + w)) 0) := by
        show AnalyticAt ℂ Ψ (φ (subalgebraInProof_8 L Ψ 0 + 0))
        rw [add_zero, hConstantCoeffEqZero]; exact hΨ
      exact AnalyticAt.comp (f := fun w => φ (subalgebraInProof_8 L Ψ 0 + w)) h3 (h2.comp h1)
    · show Ψ (φ (subalgebraInProof_8 L Ψ 0 + 0)) = x
      rw [add_zero, hConstantCoeffEqZero, hXIdentity_4]
    · have ht1Impl : Tendsto (fun w : Fin r → ℂ => subalgebraInProof_8 L Ψ 0 + w) (𝓝 0) (𝓝 (subalgebraInProof_8 L Ψ 0)) := by
        simpa using (continuous_const_add (subalgebraInProof_8 L Ψ 0)).tendsto (0 : Fin r → ℂ)
      have ht2Impl : Tendsto φ (𝓝 (subalgebraInProof_8 L Ψ 0)) (𝓝 0) := by
        have := hAnalyticAtIdentity_2.continuousAt.tendsto
        rwa [hConstantCoeffEqZero] at this
      filter_upwards [ht1Impl.eventually hright, (ht2Impl.comp ht1Impl).eventually hZImpl] with w hw1 hw2Impl
      refine ⟨hw2Impl, fun c => ?_⟩
      have h4 := congrFun hw1 c
      rw [Pi.add_apply, hEvalNeZero c] at h4
      exact h4


def addCasesMotive_3 {N ℓ embInProof_3 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin embInProof_3 → ℂ)) (J : Fin k → Fin N) :
    Fin (embInProof_3 + k) → (X N ℓ →ₗ[ℂ] ℂ) :=
  Fin.addCases (motive := fun _ => X N ℓ →ₗ[ℂ] ℂ)
    (fun i => (LinearMap.proj i : (Fin embInProof_3 → ℂ) →ₗ[ℂ] ℂ).comp h)
    (fun i => (LinearMap.proj (J i) : (Fin N → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.fst ℂ (Fin N → ℂ) (Fin ℓ → ℂ)))

theorem castAddIdentity_17 {N ℓ embInProof_3 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin embInProof_3 → ℂ)) (J : Fin k → Fin N)
    (i : Fin embInProof_3) (z : X N ℓ) : addCasesMotive_3 h J (Fin.castAdd k i) z = h z i := by
  simp [addCasesMotive_3]

theorem natAddIdentity_10 {N ℓ embInProof_3 k : ℕ} (h : X N ℓ →ₗ[ℂ] (Fin embInProof_3 → ℂ)) (J : Fin k → Fin N)
    (i : Fin k) (z : X N ℓ) : addCasesMotive_3 h J (Fin.natAdd embInProof_3 i) z = z.1 (J i) := by
  simp [addCasesMotive_3]

def continuousLinearMapProj_7 (N s ℓ : ℕ) : (Fin (N - s + ℓ) → ℂ) →L[ℂ] (AnalyticAtCarrier N s ℓ → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (finSumFinEquiv i)

theorem finSumFinEquivIdentity_2 {N s ℓ : ℕ} (y : Fin (N - s + ℓ) → ℂ) (i : AnalyticAtCarrier N s ℓ) :
    continuousLinearMapProj_7 N s ℓ y i = y (finSumFinEquiv i) := rfl

theorem singleIdentity_168 {N s ℓ : ℕ} (j : Fin (N - s + ℓ)) :
    continuousLinearMapProj_7 N s ℓ (Pi.single j 1) = Pi.single (finSumFinEquiv.symm j) 1 := by
  funext i
  rw [finSumFinEquivIdentity_2]
  by_cases hij : finSumFinEquiv i = j
  · have hi : i = finSumFinEquiv.symm j := by rw [← hij]; simp
    subst hi
    simp
  · have hi : i ≠ finSumFinEquiv.symm j := fun hh => hij (by rw [hh]; simp)
    rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hi]

theorem injectiveInProof_156 {N s ℓ : ℕ} : Function.Injective (continuousLinearMapProj_7 N s ℓ) := by
  intro y y' hy
  funext j
  have h1 := congrFun hy (finSumFinEquiv.symm j)
  simpa [finSumFinEquivIdentity_2] using h1

def submonoidInProof_6 (embInProof_3 k : ℕ) : (Fin k → ℂ) →L[ℂ] (Fin (embInProof_3 + k) → ℂ) :=
  ContinuousLinearMap.pi fun c => Fin.addCases (motive := fun _ => (Fin k → ℂ) →L[ℂ] ℂ)
    (fun _ => 0) (fun i => ContinuousLinearMap.proj i) c

theorem submonoidEqZero {embInProof_3 k : ℕ} (v : Fin k → ℂ) (i : Fin embInProof_3) : submonoidInProof_6 embInProof_3 k v (Fin.castAdd k i) = 0 := by
  simp [submonoidInProof_6]

theorem submonoidIdentity_7 {embInProof_3 k : ℕ} (v : Fin k → ℂ) (i : Fin k) :
    submonoidInProof_6 embInProof_3 k v (Fin.natAdd embInProof_3 i) = v i := by
  simp [submonoidInProof_6]

abbrev matrixInProof_322 (r M : ℕ) : Type := Σ q : Fin (r + 1), (Fin q → Fin r) × (Fin q → Fin M)

def TrdegOverCondition {N ℓ s embInProof_3 k : ℕ} (π : IdealIndRenameBindData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin embInProof_3 → ℂ)) (J : Fin k → Fin N)
    (σ : matrixInProof_322 (embInProof_3 + k) (N - s + ℓ)) : ℕ → X N ℓ → ℂ :=
  fun m z => (Matrix.of fun a b : Fin σ.1 =>
    matrixElim_9 π A P (addCasesMotive_3 (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)) z).det

theorem cardLeMatrix_8 (subfieldInvFun : AnalyticAtMatrixCondition) {N ℓ s a embInProof_3 k : ℕ} (π : IdealIndRenameBindData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin embInProof_3 → ℂ)) (J : Fin k → Fin N)
    (hsN : s ≤ N) (hℓ₁ : embInProof_3 ≤ ℓ) (hAddBound_43 : ¬ (1 ≤ k ∧ N - s + 1 ≤ k))
    (hEqInProof_84 : ¬ (s = N ∧ k = 0 ∧ ℓ = embInProof_3)) (m : ℕ) (x : X N ℓ) (hfx : ∀ i, f i m x = 0)
    (hPa : ∀ j, AnalyticAt ℂ (P j) (π.arg m x))
    (hG : matrixFderiv π A P m x ≠ 0 ∧
      ∃ Ψ : (AnalyticAtCarrier N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ ZsImpl π P m ∧ elimIsLt A s (Ψ y) = elimIsLt A s x + y) ∧
        ∀ (g : X N ℓ →ₗ[ℂ] ℂ) (i : AnalyticAtCarrier N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => g (Ψ y')) y (Pi.single i 1) * matrixFderiv π A P m (Ψ y) =
            matrixElim_9 π A P g m i (Ψ y)) :
    (∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[ZsImpl π P m] x, f i m y ≠ 0) ∨
    (∃ σ : matrixInProof_322 (embInProof_3 + k) (N - s + ℓ), TrdegOverCondition π A P h J σ m x = 0 ∧
        ∃ᶠ y in 𝓝[ZsImpl π P m] x, TrdegOverCondition π A P h J σ m y ≠ 0) ∨
    (∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
    (1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i) := by
  classical
  by_cases hF : ∃ i, f i m x = 0 ∧ ∃ᶠ y in 𝓝[ZsImpl π P m] x, f i m y ≠ 0
  · exact Or.inl hF
  right
  have hfz : ∀ i, ∀ᶠ y in 𝓝[ZsImpl π P m] x, f i m y = 0 := by
    intro i
    by_contra hc
    exact hF ⟨i, hfx i, Filter.not_eventually.1 hc⟩
  obtain ⟨hJx, Ψ, hAnalyticAtEqBy_3, hXIdentity_4, hInjectiveEqBy_8, hAevalIdentity_81, hidImpl⟩ := hG
  have hEt : Tendsto (continuousLinearMapProj_7 N s ℓ) (𝓝 0) (𝓝 0) := by
    have h1 := (continuousLinearMapProj_7 N s ℓ).continuous.tendsto 0
    rwa [map_zero] at h1
  have hAnalyticAtEqMapZero : AnalyticAt ℂ Ψ (continuousLinearMapProj_7 N s ℓ 0) := by rw [map_zero]; exact hAnalyticAtEqBy_3
  have hAnalyticAtIdentity_14 : AnalyticAt ℂ (fun y => Ψ (continuousLinearMapProj_7 N s ℓ y)) 0 :=
    AnalyticAt.comp (f := continuousLinearMapProj_7 N s ℓ) hAnalyticAtEqMapZero ((continuousLinearMapProj_7 N s ℓ).analyticAt 0)
  have hMapNeZeroIffDistinct_3 : (fun y => Ψ (continuousLinearMapProj_7 N s ℓ y)) 0 = x := by
    show Ψ (continuousLinearMapProj_7 N s ℓ 0) = x
    rw [map_zero, hXIdentity_4]
  have hIcoIdentity_3 : ∀ᶠ y in 𝓝 (0 : AnalyticAtCarrier N s ℓ → ℂ), DifferentiableAt ℂ Ψ y :=
    hAnalyticAtEqBy_3.eventually_analyticAt.mono fun y hy => hy.differentiableAt
  have hfd : ∀ y, DifferentiableAt ℂ Ψ (continuousLinearMapProj_7 N s ℓ y) →
      fderiv ℂ (fun y => Ψ (continuousLinearMapProj_7 N s ℓ y)) y = (fderiv ℂ Ψ (continuousLinearMapProj_7 N s ℓ y)).comp (continuousLinearMapProj_7 N s ℓ) :=
    fun y hy => (hy.hasFDerivAt.comp y (continuousLinearMapProj_7 N s ℓ).hasFDerivAt).fderiv
  have hInjectiveEqBy_51 : Function.Injective (fderiv ℂ (fun y => Ψ (continuousLinearMapProj_7 N s ℓ y)) 0) := by
    rw [hfd 0 (by rw [map_zero]; exact hAnalyticAtEqBy_3.differentiableAt), map_zero,
      ContinuousLinearMap.coe_comp]
    exact hInjectiveEqBy_8.comp injectiveInProof_156
  have hFinSumFinEquiv : ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ), Ψ (continuousLinearMapProj_7 N s ℓ y) ∈ ZsImpl π P m :=
    hEt.eventually (hAevalIdentity_81.mono fun y hy => hy.1)
  have hJcImpl := continuousAtMatrixFderiv π A P m x hPa
  have hD : ∀ (c : Fin (embInProof_3 + k)) (j : Fin (N - s + ℓ)),
      ∀ᶠ y in 𝓝 (0 : Fin (N - s + ℓ) → ℂ),
        (addCasesMotive_3 (h m) J c).toContinuousLinearMap
            (fderiv ℂ (fun y => Ψ (continuousLinearMapProj_7 N s ℓ y)) y (Pi.single j 1)) *
          matrixFderiv π A P m (Ψ (continuousLinearMapProj_7 N s ℓ y)) =
        matrixElim_9 π A P (addCasesMotive_3 (h m) J c) m (finSumFinEquiv.symm j) (Ψ (continuousLinearMapProj_7 N s ℓ y)) := by
    intro c j
    filter_upwards [hEt.eventually (hidImpl (addCasesMotive_3 (h m) J c) (finSumFinEquiv.symm j)),
      hEt.eventually hIcoIdentity_3] with y h1 h2
    rw [hfd y h2, ContinuousLinearMap.comp_apply, singleIdentity_168, ← h1]
    congr 1
    have h3 : HasFDerivAt (fun y' => (addCasesMotive_3 (h m) J c) (Ψ y'))
        ((addCasesMotive_3 (h m) J c).toContinuousLinearMap.comp (fderiv ℂ Ψ (continuousLinearMapProj_7 N s ℓ y)))
        (continuousLinearMapProj_7 N s ℓ y) :=
      (addCasesMotive_3 (h m) J c).toContinuousLinearMap.hasFDerivAt.comp _ h2.hasFDerivAt
    rw [h3.fderiv]
    rfl
  rcases analyticAtEqAdd_2 subfieldInvFun (ZsImpl π P m) x (fun y => Ψ (continuousLinearMapProj_7 N s ℓ y)) hAnalyticAtIdentity_14 hMapNeZeroIffDistinct_3 hInjectiveEqBy_51 hFinSumFinEquiv
      (matrixFderiv π A P m) hJcImpl hJx (fun c => (addCasesMotive_3 (h m) J c).toContinuousLinearMap)
      (fun c j => matrixElim_9 π A P (addCasesMotive_3 (h m) J c) m (finSumFinEquiv.symm j)) hD with
    ⟨q, I, J', hq, h0, hfr⟩ | ⟨γ, hCardLePow_3, hValueNonneg_24, hPowIdentity_38, hSubalgebraHrank⟩ | ⟨hMr, hinv⟩
  · left
    exact ⟨⟨⟨q, Nat.lt_succ_of_le hq⟩, I, J'⟩, h0, hfr⟩
  · right; left
    have hTendstoIdentity_7 : Tendsto γ (𝓝 0) (𝓝[ZsImpl π P m] x) :=
      tendstoInProof_14 hCardLePow_3.continuousAt hValueNonneg_24 (hSubalgebraHrank.mono fun u hu => hu.1)
    refine ⟨γ, hCardLePow_3, hValueNonneg_24, hPowIdentity_38, ?_⟩
    filter_upwards [hSubalgebraHrank, Filter.eventually_all.2 fun i => hTendstoIdentity_7.eventually (hfz i)] with u hu hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := hu.2 (Fin.castAdd k i)
      simpa [castAddIdentity_17] using h1
    · funext i
      have h1 := hu.2 (Fin.natAdd embInProof_3 i)
      simpa [natAddIdentity_10] using h1
  · right; right
    have hk : 1 ≤ k := by
      by_contra hk0Impl
      exact hEqInProof_84 ⟨by omega, by omega, by omega⟩
    have hrM : embInProof_3 + k ≤ N - s + ℓ := by
      by_contra hc
      exact hAddBound_43 ⟨hk, by omega⟩
    obtain ⟨Θ, hPowEqMulLeMulOfNonnegRight, hFrameIdentity_4, finiteIndexInProof_35⟩ := hinv hrM
    refine ⟨hk, ?_⟩
    have hCardBound_14 : Tendsto (submonoidInProof_6 embInProof_3 k) (𝓝 0) (𝓝 0) := by
      have h1 := (submonoidInProof_6 embInProof_3 k).continuous.tendsto 0
      rwa [map_zero] at h1
    have hAnalyticAtEqMapZero_2 : AnalyticAt ℂ Θ (submonoidInProof_6 embInProof_3 k 0) := by rw [map_zero]; exact hPowEqMulLeMulOfNonnegRight
    have hAnalyticAtIdentity_13 : AnalyticAt ℂ (fun v => Θ (submonoidInProof_6 embInProof_3 k v)) 0 :=
      AnalyticAt.comp (f := submonoidInProof_6 embInProof_3 k) hAnalyticAtEqMapZero_2 ((submonoidInProof_6 embInProof_3 k).analyticAt 0)
    have hSubmonoidEqMapZero : Θ (submonoidInProof_6 embInProof_3 k 0) = x := by rw [map_zero, hFrameIdentity_4]
    have logHeightLeFinrank := hCardBound_14.eventually finiteIndexInProof_35
    have hTT : Tendsto (fun v => Θ (submonoidInProof_6 embInProof_3 k v)) (𝓝 0) (𝓝[ZsImpl π P m] x) :=
      tendstoInProof_14 hAnalyticAtIdentity_13.continuousAt hSubmonoidEqMapZero (logHeightLeFinrank.mono fun v hvImpl => hvImpl.1)
    refine ⟨fun v => Θ (submonoidInProof_6 embInProof_3 k v), hAnalyticAtIdentity_13, hSubmonoidEqMapZero, ?_⟩
    filter_upwards [logHeightLeFinrank, Filter.eventually_all.2 fun i => hTT.eventually (hfz i)] with v hvImpl hf
    refine ⟨hf, ?_, ?_⟩
    · funext i
      have h1 := hvImpl.2 (Fin.castAdd k i)
      simpa [castAddIdentity_17, submonoidEqZero] using h1
    · funext i
      have h1 := hvImpl.2 (Fin.natAdd embInProof_3 i)
      simpa [natAddIdentity_10, submonoidIdentity_7] using h1


def PostCarrier {N ℓ a embInProof_3 k : ℕ} (T : ℕ → ℝ) (f : Fin a → ℕ → X N ℓ → ℂ)
    (h : ℕ → X N ℓ →ₗ[ℂ] (Fin embInProof_3 → ℂ)) (J : Fin k → Fin N) (S' : SequenceOfBlowups_2 N ℓ) : Prop :=
  FilterSubmoduleCondition T S' ∨
  (1 ≤ k ∧ ∃ D : ℕ, ∀ᶠ m in filterInProof_5, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ D ∧
     ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (J i)) G = 0) ∨
  (0 < ℓ ∧ ℓ = embInProof_3 ∧ ∀ C : ℝ, ∀ᶠ m in filterInProof_5, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m,
     ‖x.1 - t0‖ ≤ T m ^ (-C)) ∨
  subringInProof_3 S' (fun m x => ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
          ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
            (fun i => (y u).1 (J i)) = fun i => x.1 (J i)) ∨
  (1 ≤ k ∧ subringInProof_3 S' (fun m x => ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
     ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
       (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i))

def matrixInProof_844 {N ℓ s a embInProof_3 k : ℕ} (π : IdealIndRenameBindData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin embInProof_3 → ℂ))
    (J : Fin k → Fin N) : Fin a ⊕ (matrixInProof_322 (embInProof_3 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)) → ℕ → X N ℓ → Prop
  | Sum.inl i => fun m x => f i m x = 0 ∧ ∃ᶠ y in 𝓝[ZsImpl π P m] x, f i m y ≠ 0
  | Sum.inr (Sum.inl σ) => fun m x => TrdegOverCondition π A P h J σ m x = 0 ∧
      ∃ᶠ y in 𝓝[ZsImpl π P m] x, TrdegOverCondition π A P h J σ m y ≠ 0
  | Sum.inr (Sum.inr (Sum.inl _)) => fun m x =>
      ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
        ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
          (fun i => (y u).1 (J i)) = fun i => x.1 (J i)
  | Sum.inr (Sum.inr (Sum.inr _)) => fun m x =>
      1 ≤ k ∧ ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
        ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
          (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

theorem sequenceOfBlowupsContainsSpecial_2 (hS : AnalyticAtCondition_10) (hPf : TendstoFilterCondition_5) (finSumFinEquivInProof_5 : TendstoFilterCondition_10) (carrierInProof_30 : TendstoFilterCondition_3) (finSumFinEquivInProof_11 : TendstoFilterCondition_4)
    (finSumFinEquivInProof_10 : TendstoFilterCondition_6) (finSumFinEquivInProof_4 : TendstoFilterCondition_7) (finSumFinEquivInProof_7 : SequenceOfBlowupsCondition_2) (finSumFinEquivInProof_9 : TendstoFilterCondition_19) (hPolynomialEqZero_2 : TendstoFilterCondition_15) (hBaseMembership : TendstoFilterCondition_12)
    (hL2 : TendstoFilterCondition) (finSumFinEquivInProof_8 : TendstoFilterCondition_8) (finSumFinEquivInProof_6 : TendstoFilterCondition_9) {N ℓ a embInProof_3 k : ℕ} (T : ℕ → ℝ)
    (hT : Tendsto T filterInProof_5 atTop) (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin embInProof_3 → ℂ))
    (hℓ₁ : embInProof_3 ≤ ℓ) (J : Fin k → Fin N) (hJImpl : Function.Injective J) :
    ∀ (d s : ℕ) (S1 : SequenceOfBlowups_2 N ℓ), N - s = d → ContainsSpecialLinearImpl T S1 → Base T S1 →
      (∀ i, ArgCondition_3 T S1 (f i)) → (∀ i, subringInProof_3 S1 (fun m x => f i m x = 0)) → subringInProof_3 S1 (AnalyticAtCondition_4 T J) →
      TowerConstantsImpl T S1 s → ∃ S' : SequenceOfBlowups_2 N ℓ, ArgCondition_2 S' S1 ∧ ContainsSpecialLinearImpl T S' ∧ PostCarrier T f h J S' := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro s S1 hd containsSpecialLinearLog baseInProof_25 hFMemIntermediateField rEqZero hInt argInProof_13
  classical
  obtain ⟨π, A, P, htow⟩ := argInProof_13
  have hsN : s ≤ N := htow.1
  have tendstoStrictBound : ∀ S2Impl : SequenceOfBlowups_2 N ℓ, ArgCondition_2 S2Impl S1 →
      (∃ NumberFieldIndepConditionCondition : SequenceOfBlowups_2 N ℓ, ArgCondition_2 NumberFieldIndepConditionCondition S2Impl ∧ ContainsSpecialLinearImpl T NumberFieldIndepConditionCondition ∧ (FilterSubmoduleCondition T NumberFieldIndepConditionCondition ∨ TowerConstantsImpl T NumberFieldIndepConditionCondition (s + 1))) →
      ∃ S' : SequenceOfBlowups_2 N ℓ, ArgCondition_2 S' S1 ∧ ContainsSpecialLinearImpl T S' ∧ PostCarrier T f h J S' := by
    rintro S2Impl h21 ⟨NumberFieldIndepConditionCondition, h32, frameInProof_3, hW | coefficientNormMvPolynomial⟩
    · exact ⟨NumberFieldIndepConditionCondition, argCondition h32 h21, frameInProof_3, Or.inl hW⟩
    · have hs1 : s + 1 ≤ N := by
        obtain ⟨_, _, _, ht⟩ := coefficientNormMvPolynomial
        exact ht.1
      have h31 := argCondition h32 h21
      obtain ⟨mvPolynomialInProof_18, idealInProof_69, frameInProof_8, hO⟩ := ih (N - (s + 1)) (by omega) (s + 1) NumberFieldIndepConditionCondition rfl frameInProof_3
        (baseInProof_14 baseInProof_25 h31) (fun i => finSumFinEquivInProof_7 N ℓ T S1 NumberFieldIndepConditionCondition (f i) h31 (hFMemIntermediateField i))
        (fun i => subringInProof_58 (rEqZero i) h31) (subringInProof_58 hInt h31) coefficientNormMvPolynomial
      exact ⟨mvPolynomialInProof_18, argCondition idealInProof_69 h31, frameInProof_8, hO⟩
  by_cases hOneLeAdd : 1 ≤ k ∧ N - s + 1 ≤ k
  · obtain ⟨D, hD⟩ := hL2 hS N ℓ s k T hT S1 π A P baseInProof_25 htow hOneLeAdd.1 hOneLeAdd.2 J hJImpl hInt
    exact ⟨S1, subsetRfl S1, containsSpecialLinearLog, Or.inr (Or.inl ⟨hOneLeAdd.1, D, hD⟩)⟩
  by_cases hSIdentity_2 : s = N ∧ k = 0 ∧ ℓ = embInProof_3
  · obtain ⟨hSNeAdd, hk0Impl, hℓ⟩ := hSIdentity_2
    subst hSNeAdd
    by_cases hValueNonneg_25 : ℓ = 0
    · exact (finSumFinEquivInProof_8 hS _ ℓ T hT S1 π A P hValueNonneg_25 containsSpecialLinearLog baseInProof_25 htow).elim
    · obtain ⟨S', hsub, hB', hclImpl⟩ := finSumFinEquivInProof_6 hS _ ℓ T hT S1 π A P containsSpecialLinearLog baseInProof_25 htow
      exact ⟨S', hsub, hB', Or.inr (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero hValueNonneg_25, hℓ, hclImpl⟩))⟩
  have encodeInProof_10 := hPolynomialEqZero_2 N ℓ s T hT S1 π A P baseInProof_25 htow
  have hF0 := finSumFinEquivInProof_5 N ℓ T hT S1 π (fun w => ∀ j, AnalyticAt ℂ (P j) w) baseInProof_25 htow.2.1
    (Filter.eventually_all.2 fun j => (htow.2.2 j).1.eventually_analyticAt)
  have hSubringIdentity_43 : subringInProof_3 S1 (fun m x => ∀ i, f i m x = 0) :=
    (Filter.eventually_all.2 rEqZero).mono fun m hm x hx i => hm i x hx
  have hcov : ∀ᶠ m in filterInProof_5, ∀ x ∈ S1 m,
      ∃ c : Fin a ⊕ (matrixInProof_322 (embInProof_3 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)),
        x ∈ (S1 m).filter (fun x => matrixInProof_844 π A P f h J c m x) := by
    filter_upwards [encodeInProof_10, hF0, hSubringIdentity_43] with m h1 h2 h3 x hx
    rcases cardLeMatrix_8 hS.2.2.2 π A P f h J hsN hℓ₁ hOneLeAdd hSIdentity_2 m x (h3 x hx)
        (h2 x hx).self_of_nhds (h1 x hx) with ⟨i, hi⟩ | ⟨σ, hσ⟩ | h4 | h5
    · exact ⟨Sum.inl i, Finset.mem_filter.2 ⟨hx, hi⟩⟩
    · exact ⟨Sum.inr (Sum.inl σ), Finset.mem_filter.2 ⟨hx, hσ⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl ())), Finset.mem_filter.2 ⟨hx, h4⟩⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr ())), Finset.mem_filter.2 ⟨hx, h5⟩⟩
  obtain ⟨c, S2Impl, h21, hB2, ofMulPow_2⟩ := existsSequenceOfBlowupsContains hPf N ℓ T hT S1
    (Fin a ⊕ (matrixInProof_322 (embInProof_3 + k) (N - s + ℓ) ⊕ (Unit ⊕ Unit)))
    (fun c m => (S1 m).filter (fun x => matrixInProof_844 π A P f h J c m x)) containsSpecialLinearLog hcov
  have hcat : ∀ m, ∀ x ∈ S2Impl m, matrixInProof_844 π A P f h J c m x :=
    fun m x hx => (Finset.mem_filter.1 (ofMulPow_2 m hx)).2
  have hBaseIdentity_12 := baseInProof_14 baseInProof_25 h21
  have hSubringIdentity_61 := subringInProof_416 htow h21
  rcases c with i | σ | u | u
  · exact tendstoStrictBound S2Impl h21 (finSumFinEquivInProof_9 hS N ℓ s T hT S2Impl π A P (f i) hB2 hBaseIdentity_12 hSubringIdentity_61
      (finSumFinEquivInProof_7 N ℓ T S1 S2Impl (f i) h21 (hFMemIntermediateField i)) (Filter.Eventually.of_forall fun m x hx => hcat m x hx))
  · have hArgConditionIdentity : ArgCondition_3 T S2Impl (TrdegOverCondition π A P h J σ) :=
      matrixGt_75 carrierInProof_30 finSumFinEquivInProof_11 finSumFinEquivInProof_10 finSumFinEquivInProof_4 T hT S2Impl
        (fun a b m => matrixElim_9 π A P (addCasesMotive_3 (h m) J (σ.2.1 a)) m (finSumFinEquiv.symm (σ.2.2 b)))
        (fun a b => hBaseMembership N ℓ s T hT S2Impl π A P hBaseIdentity_12 hSubringIdentity_61 (fun m => addCasesMotive_3 (h m) J (σ.2.1 a))
          (finSumFinEquiv.symm (σ.2.2 b)))
    exact tendstoStrictBound S2Impl h21 (finSumFinEquivInProof_9 hS N ℓ s T hT S2Impl π A P (TrdegOverCondition π A P h J σ) hB2 hBaseIdentity_12 hSubringIdentity_61 hArgConditionIdentity
      (Filter.Eventually.of_forall fun m x hx => hcat m x hx))
  · exact ⟨S2Impl, h21, hB2, Or.inr (Or.inr (Or.inr (Or.inl
      (Filter.Eventually.of_forall fun m x hx => hcat m x hx))))⟩
  · obtain ⟨m0, x0, hx0⟩ := xMembership_33 hT hB2
    have hk : 1 ≤ k := (hcat m0 x0 hx0).1
    exact ⟨S2Impl, h21, hB2, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hk, Filter.Eventually.of_forall fun m x hx => (hcat m x hx).2⟩)))⟩

theorem sumNeClosedBall : MvPowerSeriesCondition := by
  intro hS hPf finSumFinEquivInProof_12 finSumFinEquivInProof_5 finSumFinEquivInProof_18 finSumFinEquivInProof_15 finSumFinEquivInProof_20 finSumFinEquivInProof_16 finSumFinEquivInProof_13 finSumFinEquivInProof_19 finSumFinEquivInProof_14 carrierInProof_30 finSumFinEquivInProof_11 finSumFinEquivInProof_10 finSumFinEquivInProof_17 finSumFinEquivInProof_4 finSumFinEquivInProof_7
    finSumFinEquivInProof_9 hPolynomialEqZero_2 hBaseMembership hL2 finSumFinEquivInProof_8 finSumFinEquivInProof_6 N ℓ a embInProof_3 k T hT S containsSpecialLinearLog baseInProof_25 f hFMemIntermediateField rEqZero h hℓ₁ J hJImpl hInt
  exact sequenceOfBlowupsContainsSpecial_2 hS hPf finSumFinEquivInProof_5 carrierInProof_30 finSumFinEquivInProof_11 finSumFinEquivInProof_10 finSumFinEquivInProof_4 finSumFinEquivInProof_7 finSumFinEquivInProof_9 hPolynomialEqZero_2 hBaseMembership hL2 finSumFinEquivInProof_8 finSumFinEquivInProof_6 T hT f h hℓ₁
    J hJImpl (N - 0) 0 S rfl containsSpecialLinearLog baseInProof_25 hFMemIntermediateField rEqZero hInt (towerConstants_15 T hT S)

end

end UnlikelyIntersections.F.CexpContinuousConstAddTheory

namespace UnlikelyIntersections.F

theorem finSumFinEquivInProof_2 : MvPowerSeriesCondition := CexpContinuousConstAddTheory.sumNeClosedBall

end UnlikelyIntersections.F
