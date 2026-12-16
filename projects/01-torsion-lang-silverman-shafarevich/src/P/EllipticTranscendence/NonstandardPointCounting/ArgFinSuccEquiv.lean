import P.EllipticTranscendence.NonstandardPointCounting.AnalyticAtBase

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.F

namespace CardCondition_21

noncomputable section

open Filter Topology
open scoped ContDiff

theorem analyticAtGtArg {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) (y : X N ℓ) :
    AnalyticAt ℂ (fun y' : X N ℓ => π.arg m y') y := by
  unfold IdealIndRenameBindData.arg IdealIndRenameBindData.isUnitIffEval eeImpl
  have hcoord : ∀ i : Fin ℓ, AnalyticAt ℂ (fun y' : X N ℓ => y'.2 i) y := fun i =>
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℂ (Fin N → ℂ) (Fin ℓ → ℂ))).analyticAt y
  refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_fst)
  refine analyticAt_const.mul (AnalyticAt.cexp' (analyticAt_const.mul ?_))
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hcoord i)

theorem differentiableAtGtArg {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) (y : X N ℓ) :
    DifferentiableAt ℂ (fun y' : X N ℓ => π.arg m y') y :=
  (analyticAtGtArg π m y).differentiableAt

def xiImpl {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (w : π.W N) : ℂ :=
  fderiv ℂ Q w ((0 : Fin π.r → ℂ),
    (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1)

theorem sumGt_53 {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) (y v : X N ℓ) :
    HasDerivAt (fun u : ℂ => π.arg m (y + u • v))
      (((0 : Fin π.r → ℂ), (fun j => π.isUnitIffEval m y.2 j *
        (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)), v.1) : π.W N) 0 := by
  show HasDerivAt (fun u : ℂ => (π.lam m, π.isUnitIffEval m (y + u • v).2, (y + u • v).1)) _ 0
  refine (hasDerivAt_const (0 : ℂ) (π.lam m)).prodMk (HasDerivAt.prodMk ?_ ?_)
  · rw [hasDerivAt_pi]
    intro j
    have hlinImpl : ∀ u : ℂ, π.isUnitIffEval m (y + u • v).2 j =
        π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l)
          + u * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)) := by
      intro u
      simp only [IdealIndRenameBindData.isUnitIffEval, eeImpl, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      congr 2
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h := ((((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)).const_add
      (2 * (Real.pi : ℂ) * Complex.I * (∑ l, ((π.κ j l : ℚ) : ℂ) * y.2 l))).cexp).const_mul
      (π.c m j)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall hlinImpl)
    simp [IdealIndRenameBindData.isUnitIffEval, eeImpl]
    ring
  · simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v.1).const_add y.1

theorem fderivEqArg {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) (Q : π.W N → ℂ) (y v : X N ℓ)
    (hQ : DifferentiableAt ℂ Q (π.arg m y)) :
    fderiv ℂ (fun y' => Q (π.arg m y')) y v = xiImpl π Q v (π.arg m y) := by
  have hd : DifferentiableAt ℂ (fun y' => Q (π.arg m y')) y :=
    hQ.comp y (differentiableAtGtArg π m y)
  have hLogBound_36 : HasDerivAt (fun u : ℂ => y + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
  have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLogBound_36 (by simp)
  have h2 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (sumGt_53 π m y v) (by simp)
  exact h1.unique h2

theorem fderivIdentity_83 {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (Q : π.W N → ℂ) (v1 : Fin N → ℂ) (w : π.W N) :
    xiImpl π Q (v1, 0) w = fderiv ℂ Q w (0, 0, v1) := by
  unfold xiImpl
  congr 1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rfl

theorem analyticAtInProof_44 {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (Q : π.W N → ℂ) (v : X N ℓ) (hQ : AnalyticAt ℂ Q 0) :
    AnalyticAt ℂ (xiImpl π Q v) 0 := by
  have h1 : AnalyticAt ℂ (fderiv ℂ Q) 0 := hQ.fderiv
  have h2 : AnalyticAt ℂ (fun w : π.W N => ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1)) 0 := by
    refine analyticAt_const.prod ((AnalyticAt.pi fun j => ?_).prod analyticAt_const)
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin π.p => ℂ) j).comp
      ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin π.r → ℂ) ((Fin π.p → ℂ) × (Fin N → ℂ))))).analyticAt _).mul
        analyticAt_const
  have h3 := (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)).analyticAt_bilinear
    (fderiv ℂ Q 0, ((0 : Fin π.r → ℂ),
      (fun j => (0 : π.W N).2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))
  exact AnalyticAt.comp (f := fun w : π.W N => (fderiv ℂ Q w, ((0 : Fin π.r → ℂ),
      (fun j => w.2.1 j * (2 * (Real.pi : ℂ) * Complex.I * ∑ l, ((π.κ j l : ℚ) : ℂ) * v.2 l)),
        v.1))) h3 (h1.prod h2)

theorem subringGtArg_2 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T filterInProof_5 atTop) (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ)
    (hB : Base T S) (hA : IntegralIdentityLogCondition T π S) {U : Set (π.W N)} (hU : U ∈ 𝓝 (0 : π.W N)) :
    subringInProof_3 S (fun m x => π.arg m x ∈ U) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨η, hη, hToContinuousLinearMap⟩ := hB
  have coefficientNormInProof : Tendsto (fun m => T m ^ (-η)) filterInProof_5 (𝓝 0) := (tendsto_rpow_neg_atTop hη).comp hT
  have hT2Impl : Tendsto (fun m => T m ^ (-(1 : ℝ))) filterInProof_5 (𝓝 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp hT
  filter_upwards [hToContinuousLinearMap, hA 1, π.tendstoGtLam_3 (Metric.ball_mem_nhds 0 hε), coefficientNormInProof (Iio_mem_nhds hε),
    hT2Impl (Iio_mem_nhds hε)] with m hm1 hm2Impl hMBound hltInProof_2 hDvdIdentity x hx
  have h3 : ‖π.lam m‖ < ε := by simpa using hMBound
  have h4 : T m ^ (-η) < ε := hltInProof_2
  have h5 : T m ^ (-(1 : ℝ)) < ε := hDvdIdentity
  apply hball
  rw [mem_ball_zero_iff]
  simp only [IdealIndRenameBindData.arg, Prod.norm_def]
  exact max_lt h3 (max_lt ((hm2Impl x hx).trans_lt h5) ((hm1 x hx).trans_lt h4))

theorem fderivEqZero_27 {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j k : ℕ) (hkj : k < j)
    (Q : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (hDepPos_3 : ∀ᶠ w' in 𝓝 w, Q w' = Q (w'.1, w'.2.1, A.symm (matrixEqEval j (A w'.2.2))))
    (hQ : DifferentiableAt ℂ Q w) :
    fderiv ℂ Q w (0, 0, A.symm (argInProof N k)) = 0 := by
  set v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) := (0, 0, A.symm (argInProof N k)) with hvImpl
  have hLogBound_36 : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have h1 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLogBound_36 (by simp)
  have hkeyImpl : ∀ u : ℂ, matrixEqEval j (A (w + u • v).2.2) = matrixEqEval j (A w.2.2) := by
    intro u
    funext i
    simp only [matrixEqEval, hvImpl, Prod.snd_add, Prod.smul_snd, map_add, map_smul,
      LinearEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, argInProof, smul_eq_mul]
    split_ifs with h1 h2 <;> first | rfl | omega | simp
  have hc : Tendsto (fun u : ℂ => w + u • v) (𝓝 0) (𝓝 w) := by
    simpa using hLogBound_36.continuousAt.tendsto
  have logHeightLeFinrank : (fun u : ℂ => Q (w + u • v)) =ᶠ[𝓝 0] fun _ => Q w := by
    filter_upwards [hc.eventually hDepPos_3] with u hu
    rw [hu, hkeyImpl u, hDepPos_3.self_of_nhds]
    simp [hvImpl]
  have h2 : HasDerivAt (fun u : ℂ => Q (w + u • v)) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (Q w)).congr_of_eventuallyEq logHeightLeFinrank
  exact h1.unique h2

theorem matrixFderivEqFderiv {N ℓ s : ℕ} (π : IdealIndRenameBindData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (m : ℕ) (x : X N ℓ)
    (hd : ∀ j, DifferentiableAt ℂ (P j) (π.arg m x))
    (hDepPos_3 : ∀ j : Fin s, ∀ᶠ w' in 𝓝 (π.arg m x),
      P j w' = P j (w'.1, w'.2.1, A.symm (matrixEqEval (j : ℕ) (A w'.2.2)))) :
    matrixFderiv π A P m x = ∏ j, fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (argInProof N j)) := by
  have hNormLeX : ∀ j k : Fin s, fderiv ℂ (argInProof_3 π P m j) x (argInProof_5 A k) =
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (argInProof N k)) := by
    intro j k
    rw [show argInProof_3 π P m j = fun y => P j (π.arg m y) from rfl, fderivEqArg π m (P j) x _ (hd j)]
    exact fderivIdentity_83 π (P j) _ _
  unfold matrixFderiv
  rw [Matrix.det_of_isUpperTriangular]
  · simp only [Matrix.of_apply, hNormLeX]
  · intro j k hkj
    simp only [Matrix.of_apply, hNormLeX]
    exact fderivEqZero_27 A j k (by simpa using hkj) (P j) _ (hDepPos_3 j) (hd j)

def toFunMapAdd_25 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) :
    X N ℓ →ₗ[ℂ] (AnalyticAtCarrier N s ℓ → ℂ) where
  toFun := elimIsLt A s
  map_add' z z' := by funext i; cases i <;> simp [elimIsLt]
  map_smul' c z := by funext i; cases i <;> simp [elimIsLt]

theorem cardConditionEq {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z : X N ℓ) :
    toFunMapAdd_25 A s z = elimIsLt A s z := rfl

theorem subIdentity_302 {N ℓ : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (z z' : X N ℓ) :
    elimIsLt A s (z - z') = elimIsLt A s z - elimIsLt A s z' :=
  map_sub (toFunMapAdd_25 A s) z z'

theorem elimEqSingle {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : AnalyticAtCarrier N s ℓ) :
    elimIsLt A s (elimInProof_121 A s i) = Pi.single i 1 := by
  funext i'
  cases i with
  | inl k =>
    cases i' with
    | inl k' =>
      simp only [elimIsLt, elimInProof_121, Sum.elim_inl, LinearEquiv.apply_symm_apply, argInProof, Pi.single_apply,
        Sum.inl.injEq]
      by_cases hk : k' = k
      · subst hk; simp
      · rw [if_neg hk, if_neg]
        intro h
        apply hk
        ext
        omega
    | inr l => simp [elimIsLt, elimInProof_121]
  | inr l =>
    cases i' with
    | inl k' => simp [elimIsLt, elimInProof_121]
    | inr l' => simp [elimIsLt, elimInProof_121, argInProof, Pi.single_apply, Fin.ext_iff]

theorem mvPowerSeriesIdentity {N ℓ s : ℕ} (hs : s ≤ N) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (d : X N ℓ)
    (hd : elimIsLt A s d = 0) : ∃ c : Fin s → ℂ, d = ∑ k : Fin s, c k • argInProof_5 (ℓ := ℓ) A k := by
  have h2 : d.2 = 0 := by funext l; exact congrFun hd (Sum.inr l)
  have h1 : ∀ i : Fin N, s ≤ (i : ℕ) → A d.1 i = 0 := by
    intro i hi
    have := congrFun hd (Sum.inl ⟨i - s, by omega⟩)
    simp only [elimIsLt, Sum.elim_inl, Pi.zero_apply] at this
    convert this using 2
    ext
    simp only
    omega
  refine ⟨fun k => A d.1 ⟨k, by omega⟩, ?_⟩
  ext1
  · apply A.injective
    simp only [Prod.fst_sum, Prod.smul_fst, argInProof_5, map_sum, map_smul, LinearEquiv.apply_symm_apply]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, argInProof, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hi : (i : ℕ) < s
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro k _ hk
        rw [if_neg]
        intro h
        exact hk (Fin.ext h.symm)
      · simp
    · rw [h1 i (by omega), Finset.sum_eq_zero]
      intro k _
      rw [if_neg]
      have := k.isLt
      omega
  · simp [h2, argInProof_5, Prod.snd_sum]

theorem matrixIdentity_1285 {V : Type} [AddCommGroup V] [Module ℂ V] {s : ℕ} (h : V →ₗ[ℂ] ℂ)
    (L : Fin s → V →ₗ[ℂ] ℂ) (u : Fin s → V) (v0 w : V) (c : Fin s → ℂ)
    (hvImpl : v0 = w - ∑ k, c k • u k) (hw : ∀ j, L j w = 0) :
    (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)).det =
      h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
  classical
  let M₀ : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun a b => a.elim (h (b.elim w u)) fun j => L j (b.elim w u)
  let B : Matrix (Option (Fin s)) (Option (Fin s)) ℂ :=
    Matrix.of fun b' b => b.elim (b'.elim 1 fun k => -c k) fun k => if b' = some k then 1 else 0
  have hM : (Matrix.of fun a b : Option (Fin s) =>
      a.elim (h (b.elim v0 u)) fun j => L j (b.elim v0 u)) = M₀ * B := by
    ext a b
    simp only [Matrix.mul_apply, M₀, B, Matrix.of_apply, Fintype.sum_option]
    cases a <;> cases b <;>
      simp [hvImpl, map_sum, map_smul, Finset.sum_neg_distrib, mul_comm, sub_eq_add_neg]
  have hB : B.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) B, Matrix.det_succ_row_zero,
      Fin.sum_univ_succ]
    have hsub : ((B.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix Fin.succ
        (Fin.succAbove 0)) = 1 := by
      ext i j
      simp [B, Matrix.one_apply]
    rw [hsub]
    simp [B]
  have hOneBound_23 : M₀.det = h w * (Matrix.of fun j k : Fin s => L j (u k)).det := by
    rw [← Matrix.det_submatrix_equiv_self (finSuccEquiv s) M₀, Matrix.det_succ_column_zero,
      Fin.sum_univ_succ]
    have hsub : ((M₀.submatrix (finSuccEquiv s) (finSuccEquiv s)).submatrix (Fin.succAbove 0)
        Fin.succ) = Matrix.of fun j k : Fin s => L j (u k) := by
      ext i j
      simp [M₀]
    rw [hsub]
    simp [M₀, hw]
  rw [hM, Matrix.det_mul, hB, mul_one, hOneBound_23]

theorem analyticAtEqInjective_2 {N ℓ s : ℕ} (π : IdealIndRenameBindData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (hs : s ≤ N) (m : ℕ) (x : X N ℓ)
    (hP : ∀ j, AnalyticAt ℂ (P j) (π.arg m x)) (hZImpl : ∀ j, P j (π.arg m x) = 0)
    (hJImpl : matrixFderiv π A P m x ≠ 0) :
    ∃ Ψ : (AnalyticAtCarrier N s ℓ → ℂ) → X N ℓ, AnalyticAt ℂ Ψ 0 ∧ Ψ 0 = x ∧
        Function.Injective (fderiv ℂ Ψ 0) ∧
        (∀ᶠ y in 𝓝 0, Ψ y ∈ ZsImpl π P m ∧ elimIsLt A s (Ψ y) = elimIsLt A s x + y) ∧
        ∀ (h : X N ℓ →ₗ[ℂ] ℂ) (i : AnalyticAtCarrier N s ℓ), ∀ᶠ y in 𝓝 0,
          fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) * matrixFderiv π A P m (Ψ y) =
            matrixElim_9 π A P h m i (Ψ y) := by
  classical
  have hdimLe_2 : ∀ j, AnalyticAt ℂ (argInProof_3 π P m j) x := fun j => (hP j).comp (analyticAtGtArg π m x)
  let boundedDegreeMvPolynomial_6 : X N ℓ →L[ℂ] (AnalyticAtCarrier N s ℓ → ℂ) := LinearMap.toContinuousLinearMap (toFunMapAdd_25 A s)
  have hBijOnGt : ∀ z, boundedDegreeMvPolynomial_6 z = elimIsLt A s z := fun z => rfl
  let F : X N ℓ → (Fin s → ℂ) × (AnalyticAtCarrier N s ℓ → ℂ) := fun z => (fun j => argInProof_3 π P m j z, boundedDegreeMvPolynomial_6 z)
  have hArgIdentity : ∀ z, F z = (fun j => argInProof_3 π P m j z, elimIsLt A s z) := fun z => rfl
  have hFa : AnalyticAt ℂ F x := (AnalyticAt.pi hdimLe_2).prod (boundedDegreeMvPolynomial_6.analyticAt x)
  let F' : X N ℓ →L[ℂ] (Fin s → ℂ) × (AnalyticAtCarrier N s ℓ → ℂ) :=
    (ContinuousLinearMap.pi fun j => fderiv ℂ (argInProof_3 π P m j) x).prod boundedDegreeMvPolynomial_6
  have hF' : HasFDerivAt F F' x :=
    (hasFDerivAt_pi.2 fun j => (hdimLe_2 j).differentiableAt.hasFDerivAt).prodMk boundedDegreeMvPolynomial_6.hasFDerivAt
  have hMatEqBy : ∀ v : X N ℓ, elimIsLt A s v = 0 → (∀ j, fderiv ℂ (argInProof_3 π P m j) x v = 0) → v = 0 := by
    intro v hb hj
    obtain ⟨c, hd⟩ := mvPowerSeriesIdentity hs A v hb
    have algebraMapInProof_147 : Matrix.mulVec (Matrix.of fun j k : Fin s => fderiv ℂ (argInProof_3 π P m j) x (argInProof_5 A k)) c = 0 := by
      funext j
      have := hj j
      rw [hd] at this
      simp only [map_sum, map_smul, smul_eq_mul] at this
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hc0 := Matrix.eq_zero_of_mulVec_eq_zero hJImpl algebraMapInProof_147
    rw [hd, hc0]
    simp
  have hinj : Function.Injective (F' : X N ℓ →ₗ[ℂ] (Fin s → ℂ) × (AnalyticAtCarrier N s ℓ → ℂ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hvImpl
    simp only [ContinuousLinearMap.coe_coe, F', ContinuousLinearMap.prod_apply,
      Prod.mk_eq_zero] at hvImpl
    exact hMatEqBy v hvImpl.2 fun j => congrFun hvImpl.1 j
  have hdim : Module.finrank ℂ (X N ℓ) =
      Module.finrank ℂ ((Fin s → ℂ) × (AnalyticAtCarrier N s ℓ → ℂ)) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Fintype.card_sum]
    omega
  let e : X N ℓ ≃L[ℂ] (Fin s → ℂ) × (AnalyticAtCarrier N s ℓ → ℂ) :=
    (LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv
  have he : (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (AnalyticAtCarrier N s ℓ → ℂ)) = F' := by
    exact ContinuousLinearMap.ext fun v => rfl
  have hSubIdentity_3 : HasFDerivAt F (e : X N ℓ →L[ℂ] (Fin s → ℂ) × (AnalyticAtCarrier N s ℓ → ℂ)) x := he ▸ hF'
  have hFc : ContDiffAt ℂ ω F x := hFa.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := hFc.localInverse hSubIdentity_3 hn
  have hPolynomialEqZero_2 : AnalyticAt ℂ G (F x) := (hFc.to_localInverse hSubIdentity_3 hn).analyticAt
  have hEvalNeZero : G (F x) = x := hFc.localInverse_apply_image hSubIdentity_3 hn
  have hOneLeMul_4 : ∀ᶠ q in 𝓝 (F x), F (G q) = q :=
    (hFc.hasStrictFDerivAt' hSubIdentity_3 hn).eventually_right_inverse
  let Ψ : (AnalyticAtCarrier N s ℓ → ℂ) → X N ℓ := fun y => G (F x + ((0 : Fin s → ℂ), y))
  have hstalk : F x = ((0 : Fin s → ℂ), elimIsLt A s x) := by
    rw [hArgIdentity]
    congr 1
    funext j
    exact hZImpl j
  have hPolynomialMembership : Tendsto (fun y : AnalyticAtCarrier N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) (𝓝 0) (𝓝 (F x)) := by
    have : Continuous (fun y : AnalyticAtCarrier N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) := by fun_prop
    have h := this.tendsto 0
    rwa [Prod.mk_zero_zero, add_zero] at h
  have hAnalyticAtEqBy_3 : AnalyticAt ℂ Ψ 0 := by
    have hc : AnalyticAt ℂ (fun y : AnalyticAtCarrier N s ℓ → ℂ => F x + ((0 : Fin s → ℂ), y)) 0 :=
      analyticAt_const.add (analyticAt_const.prod analyticAt_id)
    exact AnalyticAt.comp_of_eq hPolynomialEqZero_2 hc (by simp)
  have hXIdentity_4 : Ψ 0 = x := by
    show G (F x + ((0 : Fin s → ℂ), (0 : AnalyticAtCarrier N s ℓ → ℂ))) = x
    rw [Prod.mk_zero_zero, add_zero]
    exact hEvalNeZero
  have hBallEqCen : ∀ᶠ y in 𝓝 (0 : AnalyticAtCarrier N s ℓ → ℂ), F (Ψ y) = ((0 : Fin s → ℂ), elimIsLt A s x + y) := by
    filter_upwards [hPolynomialMembership.eventually hOneLeMul_4] with y hy
    show F (G (F x + ((0 : Fin s → ℂ), y))) = _
    rw [hy, hstalk]
    simp
  have hAnalyticOnNhdIdentity : ∀ᶠ z in 𝓝 x, ∀ j, AnalyticAt ℂ (argInProof_3 π P m j) z :=
    eventually_all.2 fun j => (hdimLe_2 j).eventually_analyticAt
  have hTendstoEqBy_19 : Tendsto Ψ (𝓝 0) (𝓝 x) := by
    have := hAnalyticAtEqBy_3.continuousAt.tendsto
    rwa [hXIdentity_4] at this
  have hderImpl : ∀ᶠ y in 𝓝 (0 : AnalyticAtCarrier N s ℓ → ℂ), ∀ v, elimIsLt A s (fderiv ℂ Ψ y v) = v ∧
      ∀ j, fderiv ℂ (argInProof_3 π P m j) (Ψ y) (fderiv ℂ Ψ y v) = 0 := by
    filter_upwards [hBallEqCen.eventually_nhds, hAnalyticAtEqBy_3.eventually_analyticAt, hTendstoEqBy_19.eventually hAnalyticOnNhdIdentity]
      with y hy hya nonnegativeGt v
    have distInProof_13 := hya.differentiableAt
    constructor
    · have h1 : (fun y' => boundedDegreeMvPolynomial_6 (Ψ y')) =ᶠ[𝓝 y] fun y' => elimIsLt A s x + y' := by
        filter_upwards [hy] with y' hy'
        rw [hArgIdentity] at hy'
        exact congrArg Prod.snd hy'
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => boundedDegreeMvPolynomial_6 (Ψ y')) (boundedDegreeMvPolynomial_6.comp (fderiv ℂ Ψ y)) y :=
        boundedDegreeMvPolynomial_6.hasFDerivAt.comp y distInProof_13.hasFDerivAt
      rw [h3.fderiv, fderiv_const_add, fderiv_fun_id] at h2
      simpa [hBijOnGt] using congrArg (fun L => L v) h2
    · intro j
      have h1 : (fun y' => argInProof_3 π P m j (Ψ y')) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hy] with y' hy'
        rw [hArgIdentity] at hy'
        exact congrFun (congrArg Prod.fst hy') j
      have h2 := h1.fderiv_eq (𝕜 := ℂ)
      have h3 : HasFDerivAt (fun y' => argInProof_3 π P m j (Ψ y'))
          ((fderiv ℂ (argInProof_3 π P m j) (Ψ y)).comp (fderiv ℂ Ψ y)) y :=
        (nonnegativeGt j).differentiableAt.hasFDerivAt.comp y distInProof_13.hasFDerivAt
      rw [h3.fderiv, fderiv_const_apply] at h2
      simpa using congrArg (fun L => L v) h2
  refine ⟨Ψ, hAnalyticAtEqBy_3, hXIdentity_4, ?_, ?_, ?_⟩
  · intro v v' hvv
    have h1 := (hderImpl.self_of_nhds v).1
    have h2 := (hderImpl.self_of_nhds v').1
    rw [← h1, ← h2, hvv]
  · filter_upwards [hBallEqCen] with y hy
    rw [hArgIdentity] at hy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
    exact ⟨fun j => congrFun h1 j, h2⟩
  · intro h i
    filter_upwards [hderImpl, hAnalyticAtEqBy_3.eventually_analyticAt] with y hy hya
    have hb := (hy (Pi.single i 1)).1
    have hP0 := (hy (Pi.single i 1)).2
    have hL : fderiv ℂ (fun y' => h (Ψ y')) y (Pi.single i 1) = h (fderiv ℂ Ψ y (Pi.single i 1)) := by
      have h3 : HasFDerivAt (fun y' => h (Ψ y'))
          ((LinearMap.toContinuousLinearMap h).comp (fderiv ℂ Ψ y)) y :=
        (LinearMap.toContinuousLinearMap h).hasFDerivAt.comp y hya.differentiableAt.hasFDerivAt
      rw [h3.fderiv]
      rfl
    obtain ⟨c, hc⟩ := mvPowerSeriesIdentity hs A (fderiv ℂ Ψ y (Pi.single i 1) - elimInProof_121 A s i)
      (by rw [subIdentity_302, hb, elimEqSingle, sub_self])
    rw [hL]
    exact (matrixIdentity_1285 h (fun j => (fderiv ℂ (argInProof_3 π P m j) (Ψ y) : X N ℓ →ₗ[ℂ] ℂ))
      (fun k => argInProof_5 A k) (elimInProof_121 A s i) (fderiv ℂ Ψ y (Pi.single i 1)) c
      (by rw [← hc, sub_sub_cancel]) hP0).symm

end

end CardCondition_21

open Filter Topology

theorem analyticAtEventuallyAll : TendstoFilterCondition_15 := by
  intro N ℓ s T hT S π A P hB hPointSubmoduleBound
  obtain ⟨hs, hAdm, hP⟩ := hPointSubmoduleBound
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w ∧ ∀ᶠ w' in 𝓝 w,
      P j w' = P j (w'.1, w'.2.1, A.symm (matrixEqEval (j : ℕ) (A w'.2.2)))} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j =>
      ((hP j).1.eventually_analyticAt).and (Filter.Eventually.eventually_nhds (hP j).2.1)
  have hdiscInProof_2 := CardCondition_21.subringGtArg_2 T hT S π hB hAdm hU
  have hcoordEach_2 : subringInProof_3 S (fun m x => ∀ j, P j (π.arg m x) = 0 ∧
      fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (argInProof N j)) ≠ 0) := by
    filter_upwards [eventually_all.2 fun j => (hP j).2.2.2] with m hm x hx j using hm j x hx
  filter_upwards [hdiscInProof_2, hcoordEach_2] with m hm1 hm2Impl x hx
  have hgood := hm1 x hx
  have hJImpl : matrixFderiv π A P m x ≠ 0 := by
    rw [CardCondition_21.matrixFderivEqFderiv π A P m x (fun j => (hgood j).1.differentiableAt) (fun j => (hgood j).2)]
    exact Finset.prod_ne_zero_iff.2 fun j _ => (hm2Impl x hx j).2
  exact ⟨hJImpl, CardCondition_21.analyticAtEqInjective_2 π A P hs m x (fun j => (hgood j).1) (fun j => (hm2Impl x hx j).1) hJImpl⟩

namespace CardCondition_21

noncomputable section

def lamAppend_3 {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (n : ℕ) (μ : ℕ → Fin n → ℂ) (hμ : Tendsto μ filterInProof_5 (𝓝 0)) :
    IdealIndRenameBindData ℓ where
  r := π.r + n
  p := π.p
  lam m := Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  algebraMapDistinct_2 := π.algebraMapDistinct_2
  tendstoGtLam_3 := by
    refine tendsto_pi_nhds.2 fun q => ?_
    induction q using Fin.addCases with
    | left q => simpa using tendsto_pi_nhds.1 π.tendstoGtLam_3 q
    | right q => simpa using tendsto_pi_nhds.1 hμ q

def elimInProof_127 {N ℓ s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : AnalyticAtCarrier N s ℓ) (b : Option (Fin s)) :
    X N ℓ :=
  b.elim (elimInProof_121 A s i) fun k => argInProof_5 A k

def matrixElim_13 {N ℓ s : ℕ} (π : IdealIndRenameBindData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ)
    (i : AnalyticAtCarrier N s ℓ) (ackBound_4 : Option (Fin s) → ℂ)
    (w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)) : ℂ :=
  (Matrix.of fun a b : Option (Fin s) =>
    a.elim (w.1 (Fin.natAdd π.r ((finSuccEquiv s).symm b)) + ackBound_4 b) fun j =>
      xiImpl π (P j) (elimInProof_127 A i b) ((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2)).det

theorem analyticAtGtDet_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : Type}
    [Fintype n] [DecidableEq n] (M : E → Matrix n n ℂ) (finsuppStrictBound : E)
    (hM : ∀ a b, AnalyticAt ℂ (fun w => M w a b) finsuppStrictBound) :
    AnalyticAt ℂ (fun w => (M w).det) finsuppStrictBound := by
  simp only [Matrix.det_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun a _ => hM _ _)

theorem analyticAtMatrixElim {N ℓ s : ℕ} (π : IdealIndRenameBindData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → π.W N → ℂ) (i : AnalyticAtCarrier N s ℓ) (ackBound_4 : Option (Fin s) → ℂ)
    (hP : ∀ j, AnalyticAt ℂ (P j) 0) : AnalyticAt ℂ (matrixElim_13 π A P i ackBound_4) 0 := by
  classical
  have hproj : AnalyticAt ℂ (fun w : (Fin (π.r + (s + 1)) → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ) =>
      (((fun q => w.1 (Fin.castAdd (s + 1) q)), w.2.1, w.2.2) : π.W N)) 0 := by
    refine (AnalyticAt.pi fun q => ?_).prod (AnalyticAt.prod ?_ ?_)
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
        (Fin.castAdd (s + 1) q)).comp (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.fst ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
    · exact ((ContinuousLinearMap.snd ℂ (Fin π.p → ℂ) (Fin N → ℂ)).comp
        (ContinuousLinearMap.snd ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0
  unfold matrixElim_13
  refine analyticAtGtDet_2 _ 0 fun a b => ?_
  cases a with
  | none =>
    simp only [Matrix.of_apply, Option.elim_none]
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (π.r + (s + 1)) => ℂ)
      (Fin.natAdd π.r ((finSuccEquiv s).symm b))).comp
        (ContinuousLinearMap.fst ℂ (Fin (π.r + (s + 1)) → ℂ)
          ((Fin π.p → ℂ) × (Fin N → ℂ)))).analyticAt 0).add analyticAt_const
  | some j =>
    simp only [Matrix.of_apply, Option.elim_some]
    exact AnalyticAt.comp_of_eq (analyticAtInProof_44 π (P j) (elimInProof_127 A i b) (hP j)) hproj rfl

theorem existsAckBoundTendsto {ι : Type} [Fintype ι] (ρ : ℕ → ι → ℂ) (hρ : ∀ m, ‖ρ m‖ ≤ 1) :
    ∃ ackBound_4, Tendsto ρ filterInProof_5 (𝓝 ackBound_4) := by
  obtain ⟨ackBound_4, -, h⟩ := (isCompact_closedBall (0 : ι → ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' fun m => by simpa using hρ m))
  refine ⟨ackBound_4, ?_⟩
  rw [Ultrafilter.coe_map] at h
  exact h

end

end CardCondition_21

theorem elimInProof_104 : TendstoFilterCondition_12 := by
  intro N ℓ s T hT S π A P hB hPointSubmoduleBound h i
  classical
  obtain ⟨hs, hAdm, hP⟩ := hPointSubmoduleBound
  obtain ⟨γ, hValueNonneg_24, ρ, hρ, boundedDegree_142⟩ : ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧ ∃ ρ : ℕ → Option (Fin s) → ℂ,
      (∀ m b, h m (CardCondition_21.elimInProof_127 A i b) = γ m * ρ m b) ∧ ∀ m, ‖ρ m‖ ≤ 1 := by
    let a : ℕ → Option (Fin s) → ℂ := fun m b => h m (CardCondition_21.elimInProof_127 A i b)
    have hNeInProof : ∀ m, (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ)) ≠ 0 := by
      intro m
      split_ifs with hz
      · exact one_ne_zero
      · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    refine ⟨fun m => if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ), hNeInProof,
      fun m => (if a m = 0 then 1 else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m, fun m b => ?_, fun m => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (hNeInProof m)]
    · by_cases hz : a m = 0
      · simp [hz]
      · show ‖(if a m = 0 then (1 : ℂ) else ((‖a m‖ : ℝ) : ℂ))⁻¹ • a m‖ ≤ 1
        rw [if_neg hz, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  obtain ⟨ackBound_4, hMaximalIdealEqIdeal⟩ := CardCondition_21.existsAckBoundTendsto ρ boundedDegree_142
  let μ : ℕ → Fin (s + 1) → ℂ := fun m q => ρ m (finSuccEquiv s q) - ackBound_4 (finSuccEquiv s q)
  have hμ : Tendsto μ filterInProof_5 (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun q => ?_
    have := (tendsto_pi_nhds.1 hMaximalIdealEqIdeal (finSuccEquiv s q)).sub_const (ackBound_4 (finSuccEquiv s q))
    simpa using this
  let hVNotMem := CardCondition_21.lamAppend_3 π (s + 1) μ hμ
  refine ⟨hVNotMem, CardCondition_21.matrixElim_13 π A P i ackBound_4, hAdm,
    CardCondition_21.analyticAtMatrixElim π A P i ackBound_4 (fun j => (hP j).1), γ, hValueNonneg_24, ?_⟩
  have hU : {w : π.W N | ∀ j, AnalyticAt ℂ (P j) w} ∈ 𝓝 (0 : π.W N) :=
    eventually_all.2 fun j => (hP j).1.eventually_analyticAt
  filter_upwards [CardCondition_21.subringGtArg_2 T hT S π hB hAdm hU] with m hm x hx
  have hy : ∀ᶠ y in 𝓝 x, ∀ j, AnalyticAt ℂ (P j) (π.arg m y) :=
    (CardCondition_21.analyticAtGtArg π m x).continuousAt.tendsto.eventually
      (eventually_all.2 fun j => (hm x hx j).eventually_analyticAt)
  filter_upwards [hy] with y hy'
  let matrixInProof_980 : Matrix (Option (Fin s)) (Option (Fin s)) ℂ := Matrix.of fun a b =>
    a.elim (ρ m b) fun j => CardCondition_21.xiImpl π (P j) (CardCondition_21.elimInProof_127 A i b) (π.arg m y)
  have hΦ : CardCondition_21.matrixElim_13 π A P i ackBound_4 (hVNotMem.arg m y) = matrixInProof_980.det := by
    rw [show hVNotMem.arg m y = (Fin.append (π.lam m) (μ m), π.isUnitIffEval m y.2, y.1) from rfl]
    unfold CardCondition_21.matrixElim_13
    congr 1
    ext a b
    cases a with
    | none => simp [matrixInProof_980, μ]
    | some j => simp [matrixInProof_980, IdealIndRenameBindData.arg]
  have hD : matrixElim_9 π A P (h m) m i y = (matrixInProof_980.updateRow none (γ m • matrixInProof_980 none)).det := by
    unfold matrixElim_9
    congr 1
    ext a b
    cases a with
    | none =>
      simp only [Matrix.of_apply, Option.elim_none, Matrix.updateRow_self, Pi.smul_apply,
        smul_eq_mul, matrixInProof_980]
      exact hρ m b
    | some j =>
      rw [Matrix.updateRow_ne (by simp)]
      simp only [Matrix.of_apply, Option.elim_some, matrixInProof_980]
      exact CardCondition_21.fderivEqArg π m (P j) y (CardCondition_21.elimInProof_127 A i b) (hy' j).differentiableAt
  rw [hD, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hΦ]

end UnlikelyIntersections.F
