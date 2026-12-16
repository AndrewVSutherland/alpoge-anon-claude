import P.EllipticTranscendence.NonstandardPointCounting.AnalyticAtBase

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.F.MvPolynomialAevalCondition_39

noncomputable section

open Filter Topology UnlikelyIntersections.F

section Deriv

variable {r p N : ℕ}

def fderivInProof_18 (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ :=
  fun y => fderiv ℂ h y v

theorem analyticAtFderiv {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : AnalyticAt ℂ (fderivInProof_18 v h) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hh.fderiv

theorem analyticAtFderiv_2 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    AnalyticAt ℂ ((fderivInProof_18 v)^[i] h) x := by
  induction i with
  | zero => simpa using hh
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact analyticAtFderiv ih v

def toFunMapAdd_49 (j : ℕ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := matrixEqEval j
  map_add' := by
    intro a b; funext i; simp only [matrixEqEval, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro c a; funext i; simp only [matrixEqEval, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def continuousLinearMapProd (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ) :
    ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) →L[ℂ] ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
  (ContinuousLinearMap.fst ℂ _ _).prod
    ((ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _).prod
      (LinearMap.toContinuousLinearMap (A.symm.toLinearMap ∘ₗ toFunMapAdd_49 j ∘ₗ A.toLinearMap) ∘L
        ContinuousLinearMap.snd ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _))

theorem argEq (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    continuousLinearMapProd A j w = (w.1, w.2.1, A.symm (matrixEqEval j (A w.2.2))) := rfl

theorem fderivInProof_11 {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : MvPolynomialInlCarrier A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (hvImpl : continuousLinearMapProd A j v = v) : MvPolynomialInlCarrier A j (fderivInProof_18 v h) := by
  have e : h =ᶠ[𝓝 0] h ∘ continuousLinearMapProd A j := hd
  have e' := e.fderiv (𝕜 := ℂ)
  have hc : Tendsto (continuousLinearMapProd (r := r) (p := p) A j) (𝓝 0) (𝓝 0) := by
    simpa using (continuousLinearMapProd (r := r) (p := p) A j).continuous.tendsto 0
  have ha : ∀ᶠ y in 𝓝 0, AnalyticAt ℂ h (continuousLinearMapProd A j y) := hc.eventually hh.eventually_analyticAt
  unfold MvPolynomialInlCarrier
  filter_upwards [e', ha] with y hy hay
  simp only [fderivInProof_18]
  rw [hy, fderiv_comp y hay.differentiableAt (continuousLinearMapProd A j).differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, hvImpl]
  rfl

theorem fderivInProof_13 {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : MvPolynomialInlCarrier A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (hvImpl : continuousLinearMapProd A j v = v) (i : ℕ) :
    MvPolynomialInlCarrier A j ((fderivInProof_18 v)^[i] h) := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact fderivInProof_11 (analyticAtFderiv_2 hh v i) ih v hvImpl

theorem derivEqFderiv_2 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    ∀ᶠ u in 𝓝 (0 : ℂ), deriv (fun u : ℂ => h (u • v)) u = fderivInProof_18 v h (u • v) := by
  have hc : Tendsto (fun u : ℂ => u • v) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun u : ℂ => u • v := continuous_id.smul continuous_const
    have := hcont.tendsto 0
    rwa [zero_smul] at this
  filter_upwards [hc.eventually hh.eventually_analyticAt] with u hu
  have h1 : HasDerivAt (fun u : ℂ => u • v) ((1 : ℂ) • v) u := (hasDerivAt_id u).smul_const v
  have h2 := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u h1
  rw [one_smul] at h2
  exact h2.deriv

def existsCastSubmatrix (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) (i : ℕ) : ℂ → ℂ :=
  fun u => (fderivInProof_18 v)^[i] h (u • v)

theorem derivEqAdd {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    deriv (existsCastSubmatrix v h i) =ᶠ[𝓝 0] existsCastSubmatrix v h (i + 1) := by
  filter_upwards [derivEqFderiv_2 (analyticAtFderiv_2 hh v i) v] with u hu
  show deriv (fun u => (fderivInProof_18 v)^[i] h (u • v)) u = (fderivInProof_18 v)^[i + 1] h (u • v)
  rw [hu, Function.iterate_succ_apply']

theorem iteratedDerivIdentity_8 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    existsCastSubmatrix v h i =ᶠ[𝓝 0] iteratedDeriv i (existsCastSubmatrix v h 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact (derivEqAdd hh v i).symm.trans ih.deriv

theorem addIdentity_733 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ)
    (h0 : existsCastSubmatrix v h i =ᶠ[𝓝 0] fun _ => (0 : ℂ)) (k : ℕ) :
    existsCastSubmatrix v h (i + k) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := ih.deriv
    rw [deriv_const'] at this
    exact (derivEqAdd hh v (i + k)).symm.trans this

theorem valueNeZero_414 {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (hNeInProof : ¬ existsCastSubmatrix v h 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ)) : ∃ d, existsCastSubmatrix v h d 0 ≠ 0 := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  apply hNeInProof
  have hg : AnalyticAt ℂ (existsCastSubmatrix v h 0) 0 := by
    have hl : AnalyticAt ℂ (fun u : ℂ => u • v) 0 := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.comp_of_eq hh hl (by simp)
  obtain ⟨R, hR, hRLeA⟩ := hg.exists_ball_analyticOnNhd
  have hd : ∀ n, iteratedDeriv n (existsCastSubmatrix v h 0) 0 = 0 := fun n =>
    ((iteratedDerivIdentity_8 hh v n).eq_of_nhds).symm.trans (hcon n)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
  rw [← Complex.taylorSeries_eq_on_ball' hz hRLeA.differentiableOn]
  simp [hd]

end Deriv

section ValuationFilterCondition

variable {N : ℕ}

theorem argIdentity (j : ℕ) (i : Fin N) : argInProof N j i = if (i : ℕ) = j then 1 else 0 := rfl

theorem mvPolynomialDvdAeval (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (hs : s < N) (w : Fin N → ℂ)
    (hw0 : A w ⟨s, hs⟩ ≠ 0) (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0) :
    ∃ A' : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ), A'.symm (argInProof N s) = w ∧
      (∀ j : ℕ, j < s → A'.symm (argInProof N j) = A.symm (argInProof N j)) ∧
      ∀ j : ℕ, j ≤ s → ∀ t, A'.symm (matrixEqEval j (A' t)) = A.symm (matrixEqEval j (A t)) := by
  set c0 := A w ⟨s, hs⟩ with hc0
  set v : Fin N → ℂ := A w - argInProof N s with hvImpl
  have hvs : v ⟨s, hs⟩ = c0 - 1 := by simp [hvImpl, argIdentity, hc0]
  have hvlt : ∀ i : Fin N, (i : ℕ) < s → v i = 0 := by
    intro i hi
    have : (i : ℕ) ≠ s := by omega
    simp [hvImpl, argIdentity, hw1 i hi, this]
  let M : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u + u ⟨s, hs⟩ • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Mi : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u - (u ⟨s, hs⟩ / c0) • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hM : ∀ u, M u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have hLe_76 : ∀ u, Mi u = u - (u ⟨s, hs⟩ / c0) • v := fun u => rfl
  have h1 : M.comp Mi = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, hLe_76, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  have h2 : Mi.comp M = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, hLe_76, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  let linearEquivOfLinearMap_2 : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) := LinearEquiv.ofLinearMap M Mi h1 h2
  have hMatrixDistinct : ∀ u, linearEquivOfLinearMap_2 u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have hcomm : ∀ j : ℕ, j ≤ s → ∀ u, linearEquivOfLinearMap_2 (matrixEqEval j u) = matrixEqEval j (linearEquivOfLinearMap_2 u) := by
    intro j hj u; funext i
    simp only [hMatrixDistinct, matrixEqEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsj : ¬ ((⟨s, hs⟩ : Fin N) : ℕ) < j := by simp; omega
    rw [if_neg hsj]
    split_ifs with hi
    · rw [hvlt i (by omega)]; ring
    · rfl
  refine ⟨A.trans linearEquivOfLinearMap_2.symm, ?_, ?_, ?_⟩
  · rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, hMatrixDistinct]
    have : argInProof N s ⟨s, hs⟩ = 1 := by simp [argIdentity]
    rw [this, one_smul, hvImpl, add_sub_cancel, LinearEquiv.symm_apply_apply]
  · intro j hj
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, hMatrixDistinct]
    have : argInProof N j ⟨s, hs⟩ = 0 := by simp [argIdentity]; omega
    rw [this, zero_smul, add_zero]
  · intro j hj t
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply, hcomm j hj,
      LinearEquiv.apply_symm_apply]

end ValuationFilterCondition

end

end UnlikelyIntersections.F.MvPolynomialAevalCondition_39

namespace UnlikelyIntersections.F.MvPolynomialAevalCondition_39

noncomputable section

open Filter Topology UnlikelyIntersections.F

theorem finish (finSumFinEquivInProof_5 : TendstoFilterCondition_10) (argInProof_15 : TendstoFilterCondition_5) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T filterInProof_5 atTop)
    {S : SequenceOfBlowups_2 N ℓ} {π : IdealIndRenameBindData ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : ContainsSpecialLinearImpl T S) (baseInProof_25 : Base T S) (argInProof_13 : AnalyticAtSubringCondition T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : MvPolynomialInlCarrier A s Φ) (hz : subringInProof_3 S (fun m x => Φ (π.arg m x) = 0))
    (hs : s < N) (w : Fin N → ℂ) (hw0 : A w ⟨s, hs⟩ ≠ 0)
    (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0)
    (hNeInProof : ¬ (fun u : ℂ => Φ (0, 0, u • w)) =ᶠ[𝓝 0] fun _ => (0 : ℂ)) :
    ∃ S' : SequenceOfBlowups_2 N ℓ, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ TowerConstantsImpl T S' (s + 1) := by
  classical
  set v0 : π.W N := (0, 0, w) with hv0Impl
  have hLogBound_36 : ∀ u : ℂ, u • v0 = ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ), u • w) := by
    intro u; simp [hv0Impl, Prod.smul_mk]
  have hgl : ∀ k : ℕ, existsCastSubmatrix v0 Φ k = fun u => (fderivInProof_18 v0)^[k] Φ (0, 0, u • w) := by
    intro k; funext u; simp only [existsCastSubmatrix, hLogBound_36]
  have hne' : ¬ existsCastSubmatrix v0 Φ 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    rw [hgl 0]; simpa using hNeInProof
  have hPutIdentity : matrixEqEval s (A w) = A w := by
    funext i; simp only [matrixEqEval]; split_ifs with h
    · exact (hw1 i h).symm
    · rfl
  have hEqInProof_36 : continuousLinearMapProd (r := π.r) (p := π.p) A s v0 = v0 := by
    rw [argEq]; simp [hv0Impl, hPutIdentity]
  obtain ⟨d, hd⟩ := valueNeZero_414 hΦ v0 hne'
  have hd0Impl : (fderivInProof_18 v0)^[d] Φ 0 ≠ 0 := by simpa [existsCastSubmatrix] using hd
  have logHeightLeFinrank : ∀ᶠ y in 𝓝 (0 : π.W N), (fderivInProof_18 v0)^[d] Φ y ≠ 0 :=
    (analyticAtFderiv_2 hΦ v0 d).continuousAt.eventually_ne hd0Impl
  have hdiscInProof_2 := finSumFinEquivInProof_5 N ℓ T hT S π _ baseInProof_25 argInProof_13.2.1 logHeightLeFinrank
  let F : Fin d → SequenceOfBlowups_2 N ℓ := fun i m => (S m).filter (fun x =>
    (fderivInProof_18 v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧ (fderivInProof_18 v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0)
  have hcov : ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, ∃ i, x ∈ F i m := by
    filter_upwards [hz, hdiscInProof_2] with m hm1 hm2Impl x hx
    have h1 := hm1 x hx
    have h2 := (hm2Impl x hx).self_of_nhds
    have hex : ∃ k, (fderivInProof_18 v0)^[k] Φ (π.arg m x) ≠ 0 := ⟨d, h2⟩
    have hk0Impl : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0, Function.iterate_zero, id] at this
      exact this h1
    have factorialInProof_2 : Nat.find hex ≤ d := Nat.find_min' hex h2
    refine ⟨⟨Nat.find hex - 1, by omega⟩, ?_⟩
    simp only [F, Finset.mem_filter]
    refine ⟨hx, ?_, ?_⟩
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      simpa using this
    · have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      simp only [e]; exact Nat.find_spec hex
  obtain ⟨i, S', hsub, hEmb_5, hFilterEqBy_2⟩ := argInProof_15 (X N ℓ) T hT S (Fin d) F hB hcov
  obtain ⟨A', hArg_10, hArg_22, hArg_23⟩ := mvPolynomialDvdAeval A s hs w hw0 hw1
  have hSubringIdentity_17 : subringInProof_3 S' (fun m x => (fderivInProof_18 v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧
      (fderivInProof_18 v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (hFilterEqBy_2 m hx)).2
  have hArg_4 : ∀ j : ℕ, j ≤ s → ∀ f : π.W N → ℂ, MvPolynomialInlCarrier A' j f ↔ MvPolynomialInlCarrier A j f := by
    intro j hj f; unfold MvPolynomialInlCarrier; simp only [hArg_23 j hj]
  refine ⟨S', hsub, hEmb_5, π, A', fun j => if h : (j : ℕ) < s then P ⟨j, h⟩ else
    (fderivInProof_18 v0)^[(i : ℕ)] Φ, ?_⟩
  refine ⟨by omega, fun C => subringInProof_58 (argInProof_13.2.1 C) hsub, fun j => ?_⟩
  by_cases hj : (j : ℕ) < s
  · dsimp only
    rw [dif_pos hj]
    obtain ⟨h1, h2, h3, h4⟩ := argInProof_13.2.2 ⟨j, hj⟩
    refine ⟨h1, (hArg_4 j hj.le _).2 h2, ?_, ?_⟩
    · rw [hArg_22 j hj]; exact h3
    · rw [hArg_22 j hj]; exact subringInProof_58 h4 hsub
  · have hjs : (j : ℕ) = s := by omega
    dsimp only
    rw [dif_neg hj]
    refine ⟨analyticAtFderiv_2 hΦ v0         i, ?_, ?_, ?_⟩
    · rw [hjs, hArg_4 s le_rfl]
      exact fderivInProof_13 hΦ hD v0 hEqInProof_36 i
    · rw [hjs, hArg_10]
      intro h0
      have h0Impl : existsCastSubmatrix v0 Φ i =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by rw [hgl]; exact h0
      have := (addIdentity_733 hΦ v0      i h0Impl (d - i)).self_of_nhds
      have hidImpl : (i : ℕ) + (d - i) = d := by omega
      rw [hidImpl] at this
      exact hd this
    · rw [hjs, hArg_10]
      refine hSubringIdentity_17.mono fun m hm x hx => ⟨(hm x hx).1, ?_⟩
      have := (hm x hx).2
      rw [Function.iterate_succ_apply'] at this
      exact this

end

end UnlikelyIntersections.F.MvPolynomialAevalCondition_39

namespace UnlikelyIntersections.F.MvPolynomialAevalCondition_39

noncomputable section

open Filter Topology UnlikelyIntersections.F

theorem singleIdentity_9 (a b : ℂ) : eeImpl (a + b) = eeImpl a * eeImpl b := by
  unfold eeImpl; rw [← Complex.exp_add]; ring_nf

theorem inrNeZero (a : ℂ) : eeImpl a ≠ 0 := Complex.exp_ne_zero _

theorem subIdentity_250 (a b : ℂ) : eeImpl (a - b) = eeImpl a / eeImpl b := by
  rw [eq_div_iff (inrNeZero b), ← singleIdentity_9, sub_add_cancel]

theorem normEqExp (a : ℂ) : ‖eeImpl a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold eeImpl; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

theorem mulEqPow_22 (n : ℕ) (a : ℂ) : eeImpl ((n : ℂ) * a) = eeImpl a ^ n := by
  unfold eeImpl; rw [← Complex.exp_nat_mul]; ring_nf

theorem sumIdentity_264 {ι : Type} (s : Finset ι) (f : ι → ℂ) : eeImpl (∑ i ∈ s, f i) = ∏ i ∈ s, eeImpl (f i) := by
  unfold eeImpl; rw [Finset.mul_sum, Complex.exp_sum]

theorem monoEqSubmodule {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : mono v α = ∏ i, v i ^ α i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem monoIdentity_5 {ι : Type} (v : ι → ℂ) (a b : ι →₀ ℕ) : mono v (a + b) = mono v a * mono v b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem monoNeZero {ι : Type} [Fintype ι] {v : ι → ℂ} (hvImpl : ∀ i, v i ≠ 0) (α : ι →₀ ℕ) :
    mono v α ≠ 0 := by
  rw [monoEqSubmodule]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hvImpl i)

theorem monoEqProd {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) :
    ‖mono v α‖ = ∏ i, ‖v i‖ ^ α i := by
  rw [monoEqSubmodule, norm_prod]; simp [norm_pow]

theorem monoIdentity_3 {ι : Type} [Fintype ι] (v w : ι → ℂ) (α : ι →₀ ℕ) :
    mono (fun i => v i * w i) α = mono v α * mono w α := by
  rw [monoEqSubmodule, monoEqSubmodule, monoEqSubmodule, ← Finset.prod_mul_distrib]; simp [mul_pow]

def asIdealEqP {ι : Type} (α : ι →₀ ℕ) : ℕ := α.sum fun _ n => n

theorem finsuppIdentity_4 {ι : Type} [Fintype ι] (α : ι →₀ ℕ) : asIdealEqP α = ∑ i, α i :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem monoIdentity_15 {ι : Type} [Fintype ι] (u : ℂ) (v : ι → ℂ) (α : ι →₀ ℕ) :
    mono (u • v) α = u ^ asIdealEqP α * mono v α := by
  rw [monoEqSubmodule, monoEqSubmodule, finsuppIdentity_4, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp [mul_pow]

theorem monoIdentity_16 {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β : Fin π.p →₀ ℕ) :
    mono (π.isUnitIffEval m E) β = mono (π.c m) β * eeImpl (∑ i, ((zilberPinkHeightsIdentity π.κ β i : ℚ) : ℂ) * E i) := by
  have h1 : π.isUnitIffEval m E = fun j => π.c m j * eeImpl (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) := rfl
  rw [h1, monoIdentity_3]
  congr 1
  rw [monoEqSubmodule]
  simp only [← mulEqPow_22, ← sumIdentity_264]
  congr 1
  unfold zilberPinkHeightsIdentity
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_natCast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem tendstoGtFilter_9 {f : ℕ → ℝ} (h : Tendsto (fun m => |f m|) filterInProof_5 atTop) :
    Tendsto f filterInProof_5 atTop ∨ Tendsto (fun m => -f m) filterInProof_5 atTop := by
  have h0 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), 0 ≤ f m ∨ f m < 0 :=
    Filter.Eventually.of_forall fun m => le_or_gt 0 (f m)
  rcases (Ultrafilter.eventually_or).mp h0 with h1 | h1
  · left
    exact h.congr' (h1.mono fun m hm => abs_of_nonneg hm)
  · right
    exact h.congr' (h1.mono fun m hm => abs_of_neg hm)

theorem filterInProof_21 {α : Type} {T : ℕ → ℝ} (hT : Tendsto T filterInProof_5 atTop) {S : ArgCarrier α}
    (hB : ContainsSpecialLinearImpl T S) : ∀ᶠ m in filterInProof_5, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  filter_upwards [h, hT.eventually_ge_atTop 1] with m hm h1
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have : 0 < (S m).card := by exact_mod_cast this.trans_le hm
  exact Finset.card_pos.mp this

theorem eventuallyNeAnd (finSumFinEquivInProof_5 : TendstoFilterCondition_10) {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T filterInProof_5 atTop) {S : SequenceOfBlowups_2 N ℓ}
    {π : IdealIndRenameBindData ℓ} (hB : ContainsSpecialLinearImpl T S) (baseInProof_25 : Base T S) (hA : IntegralIdentityLogCondition T π S) {Φ : π.W N → ℂ}
    (hΦ : ContinuousAt Φ 0) (h0 : Φ 0 ≠ 0) (hz : subringInProof_3 S (fun m x => Φ (π.arg m x) = 0)) : False := by
  have logHeightLeFinrank : ∀ᶠ y in 𝓝 (0 : π.W N), Φ y ≠ 0 := hΦ.eventually_ne h0
  have hdiscInProof_2 := finSumFinEquivInProof_5 N ℓ T hT S π _ baseInProof_25 hA logHeightLeFinrank
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := ((hdiscInProof_2.and hz).and (filterInProof_21 hT hB)).exists
  obtain ⟨x, hx⟩ := h3
  exact (h1 x hx).self_of_nhds (h2 x hx)

theorem tendstoGtAppend {a b : ℕ} (f : ℕ → Fin a → ℂ) (g : ℕ → Fin b → ℂ)
    (hf : Tendsto f filterInProof_5 (𝓝 0)) (hg : Tendsto g filterInProof_5 (𝓝 0)) :
    Tendsto (fun m => Fin.append (f m) (g m)) filterInProof_5 (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, Pi.zero_apply]; exact tendsto_pi_nhds.mp hf i
  · simp only [Fin.append_right, Pi.zero_apply]; exact tendsto_pi_nhds.mp hg i

def lamAppend_2 {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ filterInProof_5 (𝓝 0)) : IdealIndRenameBindData ℓ where
  r := π.r + k
  p := π.p
  lam := fun m => Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  algebraMapDistinct_2 := π.algebraMapDistinct_2
  tendstoGtLam_3 := tendstoGtAppend _ _ π.tendstoGtLam_3 hμ

theorem lamAppendIdentity_2 {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ filterInProof_5 (𝓝 0)) :
    (lamAppend_2 π k μ hμ).isUnitIffEval = π.isUnitIffEval := rfl

theorem lamAppend_4 {N ℓ : ℕ} {T : ℕ → ℝ} {S : SequenceOfBlowups_2 N ℓ} {π : IdealIndRenameBindData ℓ} (k : ℕ) (μ : ℕ → Fin k → ℂ)
    (hμ : Tendsto μ filterInProof_5 (𝓝 0)) (h : IntegralIdentityLogCondition T π S) : IntegralIdentityLogCondition T (lamAppend_2 π k μ hμ) S := h

def lamAppend_6 {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) : IdealIndRenameBindData ℓ where
  r := π.r
  p := π.p + k
  lam := π.lam
  c := fun m => Fin.append (π.c m) (c' m)
  κ := Fin.append π.κ κ'
  algebraMapDistinct_2 := by
    intro m j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact π.algebraMapDistinct_2 m i
    · simp only [Fin.append_right]; exact hc m i
  tendstoGtLam_3 := π.tendstoGtLam_3

theorem lamAppendEqAppend_4 {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) (m : ℕ) (E : Fin ℓ → ℂ) :
    (lamAppend_6 π k c' κ' hc).isUnitIffEval m E =
      Fin.append (π.isUnitIffEval m E) (fun i => c' m i * eeImpl (∑ l, ((κ' i l : ℚ) : ℂ) * E l)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [IdealIndRenameBindData.isUnitIffEval, lamAppend_6, Fin.append_left]
  · simp [IdealIndRenameBindData.isUnitIffEval, lamAppend_6, Fin.append_right]

theorem lamAppend_5 {N ℓ : ℕ} {T : ℕ → ℝ} {S : SequenceOfBlowups_2 N ℓ} {π : IdealIndRenameBindData ℓ} (k : ℕ) (c' : ℕ → Fin k → ℂ)
    (κ' : Fin k → Fin ℓ → ℚ) (hc : ∀ m i, c' m i ≠ 0) (h : IntegralIdentityLogCondition T π S)
    (hn : ∀ C : ℝ, subringInProof_3 S (fun m x => ∀ i,
      ‖c' m i * eeImpl (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) :
    IntegralIdentityLogCondition T (lamAppend_6 π k c' κ' hc) S := by
  intro C
  filter_upwards [h C, hn C] with m h1 h2 x hx
  rw [lamAppendEqAppend_4]
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (h1 x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans (h1 x hx)
  · rw [Fin.append_right]; exact h2 x hx i

def tendstoGtCoeff (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : Fin (N - s) → ℂ := fun k => u ⟨s + k, by omega⟩

def mvPolynomialIdentity_6 (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then c ⟨i - s, by omega⟩ else 0

theorem cIdentity_81 (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : tendstoGtCoeff s (mvPolynomialIdentity_6 s c) = c := by
  funext k; simp [tendstoGtCoeff, mvPolynomialIdentity_6]

theorem difPosIfNegEq (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : mvPolynomialIdentity_6 s (tendstoGtCoeff s u) = matrixEqEval s u := by
  funext i; simp only [mvPolynomialIdentity_6, tendstoGtCoeff, matrixEqEval]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]; congr 1; ext; simp; omega
  · rw [dif_neg h, if_pos (by omega)]

theorem argEq_2 (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : tendstoGtCoeff s (matrixEqEval s u) = tendstoGtCoeff s u := by
  funext k; simp [tendstoGtCoeff, matrixEqEval]

theorem argEq_3 (s : ℕ) {N : ℕ} (a : ℂ) (u : Fin N → ℂ) : tendstoGtCoeff s (a • u) = a • tendstoGtCoeff s u := rfl

theorem valueEqZero_1131 (s : ℕ) {N : ℕ} : tendstoGtCoeff s (0 : Fin N → ℂ) = 0 := rfl

def toFunMapAdd_33 (s : ℕ) {N : ℕ} : (Fin N → ℂ) →ₗ[ℂ] (Fin (N - s) → ℂ) where
  toFun := tendstoGtCoeff s
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def toFunMapAdd_17 (s : ℕ) {N : ℕ} : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := mvPolynomialIdentity_6 s
  map_add' := by intro a b; funext i; simp only [mvPolynomialIdentity_6, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro a b; funext i; simp only [mvPolynomialIdentity_6, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem analyticAtInProof_13 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →ₗ[ℂ] F) (x : E) : AnalyticAt ℂ L x := by
  have := (LinearMap.toContinuousLinearMap L).analyticAt x
  rwa [LinearMap.coe_toContinuousLinearMap'] at this

theorem analyticAtGtMono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (hf : ∀ i, AnalyticAt ℂ (fun y => f y i) x) (α : ι →₀ ℕ) :
    AnalyticAt ℂ (fun y => mono (f y) α) x := by
  simp only [monoEqSubmodule]
  exact Finset.analyticAt_fun_prod _ fun i _ => (hf i).pow _

end

end UnlikelyIntersections.F.MvPolynomialAevalCondition_39

namespace UnlikelyIntersections.F.MvPolynomialAevalCondition_39

noncomputable section

open Filter Topology UnlikelyIntersections.F

theorem analyticAtInProof_27 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (h : ∀ i, AnalyticAt ℂ (fun y => f y i) x) : AnalyticAt ℂ f x :=
  analyticAt_pi_iff.mpr h

def valGt_3 {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (β : Fin p →₀ ℕ) : ℝ := ∑ j, (β j : ℝ) * u m j

def TendstoValGtCondition {p : ℕ} (u : ℕ → Fin p → ℝ) (β β' : Fin p →₀ ℕ) : Prop :=
  Tendsto (fun m => valGt_3 u m β' - valGt_3 u m β) filterInProof_5 atTop

theorem valGtIdentity_4 {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (a b : Fin p →₀ ℕ) :
    valGt_3 u m (a + b) = valGt_3 u m a + valGt_3 u m b := by
  simp [valGt_3, add_mul, Finset.sum_add_distrib]

theorem valGtEqZero {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) : valGt_3 u m 0 = 0 := by simp [valGt_3]

theorem isStrictTotalOrderInProof {p : ℕ} {u : ℕ → Fin p → ℝ}
    (hu : ∀ γ : Fin p → ℤ, γ ≠ 0 → Tendsto (fun m => |∑ j, (γ j : ℝ) * u m j|) filterInProof_5 atTop) :
    IsStrictTotalOrder (Fin p →₀ ℕ) (TendstoValGtCondition u) where
  trichotomous a b hab hba := by
    by_contra hNeInProof
    let γ : Fin p → ℤ := fun j => (b j : ℤ) - a j
    have hγ : γ ≠ 0 := by
      intro h; apply hNeInProof; ext j
      have := congrFun h j
      simp only [γ, Pi.zero_apply, sub_eq_zero] at this
      exact_mod_cast this.symm
    have key : (fun m => ∑ j, (γ j : ℝ) * u m j) = fun m => valGt_3 u m b - valGt_3 u m a := by
      funext m; simp [γ, valGt_3, sub_mul, Finset.sum_sub_distrib]
    rcases tendstoGtFilter_9 (hu γ hγ) with h | h
    · rw [key] at h; exact hab h
    · apply hba
      unfold TendstoValGtCondition
      refine h.congr fun m => ?_
      have := congrFun key m
      rw [this]; ring
  irrefl a h := by
    unfold TendstoValGtCondition at h
    simp only [sub_self] at h
    exact not_tendsto_const_atTop (0 : ℝ) filterInProof_5 h
  trans a b c h1 h2 := by
    unfold TendstoValGtCondition at *
    rw [tendsto_atTop] at *
    intro x
    filter_upwards [h1 (x / 2), h2 (x / 2)] with m hm1 hm2Impl
    linarith

theorem unfoldInProof_24 {p : ℕ} {u : ℕ → Fin p → ℝ} {a b : Fin p →₀ ℕ} (c : Fin p →₀ ℕ)
    (h : TendstoValGtCondition u a b) : TendstoValGtCondition u (a + c) (b + c) := by
  unfold TendstoValGtCondition at *
  refine h.congr fun m => ?_
  rw [valGtIdentity_4, valGtIdentity_4]; ring

theorem unfoldPush {p : ℕ} {u : ℕ → Fin p → ℝ} {T : ℕ → ℝ} (hT : Tendsto T filterInProof_5 atTop)
    (differentiableOnEqExp : ∀ᶠ m in filterInProof_5, ∀ j, Real.log (T m) ≤ u m j) {b : Fin p →₀ ℕ} (hb : b ≠ 0) :
    TendstoValGtCondition u 0 b := by
  unfold TendstoValGtCondition
  obtain ⟨j0Impl, hj0⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; push Not at h; exact hb (Finsupp.ext h)
  refine tendsto_atTop_mono' filterInProof_5 ?_ (Real.tendsto_log_atTop.comp hT)
  filter_upwards [differentiableOnEqExp, hT.eventually_ge_atTop 1] with m hm coefficientNormInProof
  have hAlgebraMapNeZero : 0 ≤ Real.log (T m) := Real.log_nonneg coefficientNormInProof
  rw [valGtEqZero, sub_zero, Function.comp_apply]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (b j : ℝ) * u m j := fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (hAlgebraMapNeZero.trans (hm j))
  have h1 : (b j0Impl : ℝ) * u m j0Impl ≤ valGt_3 u m b :=
    Finset.single_le_sum hnn (Finset.mem_univ j0Impl)
  have h2 : (1 : ℝ) ≤ b j0Impl := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
  have h3 : u m j0Impl ≤ (b j0Impl : ℝ) * u m j0Impl := by nlinarith [hm j0Impl]
  linarith [hm j0Impl]

theorem valueNeZero_556 {ℓ : ℕ} (ρ : IdealIndRenameBindData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin ρ.p) : ρ.isUnitIffEval m E j ≠ 0 :=
  mul_ne_zero (ρ.algebraMapDistinct_2 m j) (inrNeZero _)

end

end UnlikelyIntersections.F.MvPolynomialAevalCondition_39

namespace UnlikelyIntersections.F.MvPolynomialAevalCondition_39

noncomputable section

open Filter Topology UnlikelyIntersections.F

theorem lamAppendEqNorm {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) filterInProof_5 (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : ‖(π.lamAppend b hb hlam).isUnitIffEval m E j‖ = ‖π.isUnitIffEval m E j‖ / ‖b m j‖ := by
  simp only [IdealIndRenameBindData.isUnitIffEval, IdealIndRenameBindData.lamAppend, norm_mul, norm_div]; ring

theorem lamAppendIdentity {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) filterInProof_5 (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) :
    (π.lamAppend b hb hlam).lam m (Fin.natAdd π.r j) * (π.lamAppend b hb hlam).isUnitIffEval m E j = π.isUnitIffEval m E j := by
  simp only [IdealIndRenameBindData.isUnitIffEval, IdealIndRenameBindData.lamAppend, Fin.append_right]
  field_simp [hb m j]

theorem lamAppendEqAppend {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) filterInProof_5 (𝓝 0)) (m : ℕ) (i : Fin π.r) :
    (π.lamAppend b hb hlam).lam m (Fin.castAdd π.p i) = π.lam m i := by
  simp only [IdealIndRenameBindData.lamAppend, Fin.append_left]

theorem tendstoDistinct (hMap_2 : NumberFieldLamCondition) (argInProof_18 : TendstoFilterCondition_13) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T filterInProof_5 atTop) {S : SequenceOfBlowups_2 N ℓ} {π : IdealIndRenameBindData ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {Φ : π.W N → ℂ} (hB : ContainsSpecialLinearImpl T S) (hA : IntegralIdentityLogCondition T π S) (hΦ : AnalyticAt ℂ Φ 0) (hD : MvPolynomialInlCarrier A s Φ) :
    ∃ (ρ : IdealIndRenameBindData ℓ) (complexInProof_23 : ρ.W N → ℂ) (x0 : ℕ → X N ℓ), DepSubmoduleSubgroupEquivDepData ρ π ∧ IntegralIdentityLogCondition T ρ S ∧
      AnalyticAt ℂ complexInProof_23 0 ∧ MvPolynomialInlCarrier A s complexInProof_23 ∧ (∀ m y, complexInProof_23 (ρ.arg m y) = Φ (π.arg m y)) ∧
      (∀ᶠ m in filterInProof_5, x0 m ∈ S m) ∧
      ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.isUnitIffEval m (x0 m).2 j‖|) filterInProof_5 atTop := by
  classical
  have hNeInProof := filterInProof_21 hT hB
  let x0 : ℕ → X N ℓ := fun m => if h : (S m).Nonempty then h.choose else 0
  have hx0 : ∀ᶠ m in filterInProof_5, x0 m ∈ S m := hNeInProof.mono fun m hm => by
    simp only [x0, dif_pos hm]; exact hm.choose_spec
  let v : ℕ → Fin π.p → ℝ := fun m j => -Real.log ‖π.isUnitIffEval m (x0 m).2 j‖
  obtain ⟨sh, hHP, hIndepIdentity_3, hArg_17⟩ := hMap_2 T hT π.p v
  let b : ℕ → Fin π.p → ℂ := fun m j => ((Real.exp (-sh m j) : ℝ) : ℂ)
  have hb : ∀ m j, b m j ≠ 0 := fun m j => by
    simp only [b, ne_eq, Complex.ofReal_eq_zero]; exact Real.exp_ne_zero _
  have hnb : ∀ m j, ‖b m j‖ = Real.exp (-sh m j) := fun m j => by
    simp only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbt : Tendsto b filterInProof_5 (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro j
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hHP j)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    simpa [b, Function.comp_def] using h2
  have hAevalEqMapInv : ∀ᶠ m in filterInProof_5, ∀ j, ‖(b m j)⁻¹‖ ≤ T m := by
    filter_upwards [hIndepIdentity_3, hT.eventually_gt_atTop 0] with m hm hTm j
    rw [norm_inv, hnb, ← Real.exp_neg, neg_neg]
    calc Real.exp (sh m j) ≤ Real.exp (Real.log (T m)) := Real.exp_le_exp.mpr (hm j)
      _ = T m := Real.exp_log hTm
  obtain ⟨hlam, hArg_11, hArg_25⟩ := argInProof_18 N ℓ T hT S π b hb hbt hAevalEqMapInv
  have hu : ∀ m (j : Fin π.p),
      -Real.log ‖(π.lamAppend b hb hlam).isUnitIffEval m (x0 m).2 j‖ = v m j - sh m j := by
    intro m j
    rw [lamAppendEqNorm, hnb, Real.log_div (norm_ne_zero_iff.mpr (valueNeZero_556 π m _ j))
      (Real.exp_pos _).ne', Real.log_exp]
    simp only [v]; ring
  have h00Impl : ((fun i => (0 : (π.lamAppend b hb hlam).W N).1 (Fin.castAdd π.p i),
      fun j => (0 : (π.lamAppend b hb hlam).W N).1 (Fin.natAdd π.r j) *
        (0 : (π.lamAppend b hb hlam).W N).2.1 j, (0 : (π.lamAppend b hb hlam).W N).2.2) : π.W N) = 0 := by
    refine Prod.ext (funext fun i => rfl) (Prod.ext (funext fun j => ?_) rfl)
    show (0 : ℂ) * 0 = 0
    exact mul_zero 0
  refine ⟨π.lamAppend b hb hlam, fun w => Φ (fun i => w.1 (Fin.castAdd π.p i),
    fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2), x0, hArg_11, hArg_25 hA, ?_, ?_, ?_, hx0, ?_⟩
  · let Z := (π.lamAppend b hb hlam).W N
    refine AnalyticAt.comp_of_eq hΦ ?_ ?_
    · refine AnalyticAt.prod (analyticAtInProof_27 fun i => ?_) (AnalyticAt.prod (analyticAtInProof_27 fun j => ?_) ?_)
      · exact analyticAtInProof_13 (E := Z) (LinearMap.proj (Fin.castAdd π.p i) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact (analyticAtInProof_13 (E := Z) (LinearMap.proj (Fin.natAdd π.r j) ∘ₗ LinearMap.fst ℂ _ _) 0).mul
          (analyticAtInProof_13 (E := Z) (LinearMap.proj j ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0)
      · exact analyticAtInProof_13 (E := Z) (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact h00Impl
  ·
    have hc : Tendsto (fun w : (π.lamAppend b hb hlam).W N => ((fun i => w.1 (Fin.castAdd π.p i),
        fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun w : (π.lamAppend b hb hlam).W N => ((fun i => w.1 (Fin.castAdd π.p i),
          fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) := by
        refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
          (continuous_pi fun j => ?_) ?_)
        · exact (continuous_apply _).comp continuous_fst
        · exact ((continuous_apply _).comp continuous_fst).mul
            ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
        · exact continuous_snd.comp continuous_snd
      have := hcont.tendsto 0
      rwa [h00Impl] at this
    have := hc.eventually hD
    unfold MvPolynomialInlCarrier
    filter_upwards [this] with w hw
    exact hw
  · intro m y
    simp only [IdealIndRenameBindData.arg]
    congr 1
    refine Prod.ext (funext fun i => lamAppendEqAppend π b hb hlam m i) (Prod.ext (funext fun j => ?_) rfl)
    exact lamAppendIdentity π b hb hlam m y.2 j
  · intro γ hγ
    show Tendsto (fun m => |∑ j : Fin π.p, (γ j : ℝ) *
      -Real.log ‖(π.lamAppend b hb hlam).isUnitIffEval m (x0 m).2 j‖|) filterInProof_5 atTop
    simp only [hu]
    exact hArg_17 γ hγ

end

end UnlikelyIntersections.F.MvPolynomialAevalCondition_39

namespace UnlikelyIntersections.F.MvPolynomialAevalCondition_39

noncomputable section

open Filter Topology UnlikelyIntersections.F

theorem sMemEval (finSumFinEquivInProof_5 : TendstoFilterCondition_10) (argInProof_21 : IsStrictTotalOrderCondition_2) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T filterInProof_5 atTop)
    {S : SequenceOfBlowups_2 N ℓ} {ρ : IdealIndRenameBindData ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {complexInProof_23 : ρ.W N → ℂ}
    (baseInProof_25 : Base T S) (hA : IntegralIdentityLogCondition T ρ S) (hΦ : AnalyticAt ℂ complexInProof_23 0) (hD : MvPolynomialInlCarrier A s complexInProof_23)
    (x0 : ℕ → X N ℓ) (hx0 : ∀ᶠ m in filterInProof_5, x0 m ∈ S m)
    (hγ : ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
      Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.isUnitIffEval m (x0 m).2 j‖|) filterInProof_5 atTop) :
    ∃ (r' : ℕ) (lp : ℕ → Fin r' → ℂ), Tendsto lp filterInProof_5 (𝓝 0) ∧
      ∃ (Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))
        (a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ)
        (U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
          (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ),
        Set.InjOn (zilberPinkHeightsIdentity ρ.κ) (Prod.snd '' (Af : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))) ∧
        (∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
        subringInProof_3 S (fun m x => ∀ᶠ y in 𝓝 x, complexInProof_23 (ρ.arg m y) =
          ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (tendstoGtCoeff s (A y.1)) q.1 * mono (ρ.isUnitIffEval m y.2) q.2 *
            U q (ρ.lam m, lp m, tendstoGtCoeff s (A y.1), ρ.isUnitIffEval m y.2)) := by
  classical
  let u : ℕ → Fin ρ.p → ℝ := fun m j => -Real.log ‖ρ.isUnitIffEval m (x0 m).2 j‖
  have hlt : IsStrictTotalOrder (Fin ρ.p →₀ ℕ) (TendstoValGtCondition u) := isStrictTotalOrderInProof (u := u) hγ
  have logNumberField_4 : ∀ᶠ m in filterInProof_5, ∀ j, Real.log (T m) ≤ u m j := by
    filter_upwards [hA 1, hx0, hT.eventually_gt_atTop 0] with m h1 h2 hTm j
    have h3 : ‖ρ.isUnitIffEval m (x0 m).2 j‖ ≤ (T m)⁻¹ := by
      have := (norm_le_pi_norm _ j).trans (h1 _ h2); rwa [Real.rpow_neg_one] at this
    have h4 : 0 < ‖ρ.isUnitIffEval m (x0 m).2 j‖ := norm_pos_iff.mpr (valueNeZero_556 ρ m _ j)
    have := Real.log_le_log h4 h3
    rw [Real.log_inv] at this
    simp only [u]; linarith
  have hzeroImpl : ∀ β : Fin ρ.p →₀ ℕ, β ≠ 0 → TendstoValGtCondition u 0 β := fun β hβ => unfoldPush hT logNumberField_4 hβ
  have haddImpl : ∀ a b c : Fin ρ.p →₀ ℕ, TendstoValGtCondition u a b → TendstoValGtCondition u (a + c) (b + c) :=
    fun a b c h => unfoldInProof_24 c h
  obtain ⟨r', β, β', hPowEqLeSelfPow_11, hrep⟩ :=
    argInProof_21 (Fin ρ.r) (Fin (N - s)) (Fin ρ.p) ℓ (TendstoValGtCondition u) hlt haddImpl hzeroImpl ρ.κ
  let lp : ℕ → Fin r' → ℂ := fun m i =>
    mono (ρ.isUnitIffEval m (x0 m).2) (β i) / mono (ρ.isUnitIffEval m (x0 m).2) (β' i)
  have hnorm : ∀ m (γ : Fin ρ.p →₀ ℕ), ‖mono (ρ.isUnitIffEval m (x0 m).2) γ‖ = Real.exp (-valGt_3 u m γ) := by
    intro m γ
    rw [monoEqProd, valGt_3, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h4 : 0 < ‖ρ.isUnitIffEval m (x0 m).2 j‖ := norm_pos_iff.mpr (valueNeZero_556 ρ m _ j)
    rw [show -((γ j : ℝ) * u m j) = ((γ j : ℕ) : ℝ) * Real.log ‖ρ.isUnitIffEval m (x0 m).2 j‖ by
      simp only [u]; ring]
    rw [← Real.log_pow, Real.exp_log (pow_pos h4 _)]
  have hlpImpl : Tendsto lp filterInProof_5 (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have : (fun m => ‖lp m i‖) = fun m => Real.exp (-(valGt_3 u m (β i) - valGt_3 u m (β' i))) := by
      funext m; simp only [lp, norm_div, hnorm]; rw [← Real.exp_sub]; congr 1; ring
    rw [this]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (hPowEqLeSelfPow_11 i).1
  have hrel : ∀ m E i, mono (ρ.isUnitIffEval m E) (β i) = lp m i * mono (ρ.isUnitIffEval m E) (β' i) := by
    intro m E i
    simp only [lp]
    simp only [monoIdentity_16]
    rw [(hPowEqLeSelfPow_11 i).2]
    have h1 := monoNeZero (ρ.algebraMapDistinct_2 m) (β' i)
    have h2 := inrNeZero (∑ l, ((zilberPinkHeightsIdentity ρ.κ (β' i) l : ℚ) : ℂ) * (x0 m).2 l)
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h1 h2)]
    ring
  let Z := (Fin ρ.r → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ)
  let Ψ : Z → ℂ := fun z => complexInProof_23 (z.1, z.2.2, A.symm (mvPolynomialIdentity_6 s z.2.1))
  have hp0 : mvPolynomialIdentity_6 s (0 : Fin (N - s) → ℂ) = 0 := (toFunMapAdd_17 s).map_zero
  have hΨ : AnalyticAt ℂ Ψ 0 := by
    refine AnalyticAt.comp_of_eq hΦ (analyticAtInProof_13 (E := Z) (LinearMap.prod (LinearMap.fst ℂ _ _)
      (LinearMap.prod (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)
        (A.symm.toLinearMap ∘ₗ toFunMapAdd_17 s ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _))) 0) ?_
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show A.symm (mvPolynomialIdentity_6 s (0 : Fin (N - s) → ℂ)) = 0
    rw [hp0, map_zero]
  obtain ⟨Af, a, U, hinj, hU, logHeightLeFinrank⟩ := hrep Ψ hΨ
  let hVNotMem := lamAppend_2 ρ r' lp hlpImpl
  have hA2 : IntegralIdentityLogCondition T hVNotMem S := hA
  let DerivationMvPowerSeriesCondition := hVNotMem.W N
  let laurentSeries : DerivationMvPowerSeriesCondition → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun i => w.1 (Fin.castAdd r' i), fun i => w.1 (Fin.natAdd ρ.r i),
      tendstoGtCoeff s (A w.2.2), w.2.1)
  have hLz : Tendsto laurentSeries (𝓝 0) (𝓝 0) := by
    have hcont : Continuous laurentSeries := by
      refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
        (continuous_pi fun i => ?_) (Continuous.prodMk ?_ ?_))
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_pi fun k => continuous_apply _).comp
          (A.toLinearMap.continuous_of_finiteDimensional.comp (continuous_snd.comp continuous_snd))
      · exact continuous_fst.comp continuous_snd
    have h0 : laurentSeries 0 = 0 := by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      show tendstoGtCoeff s (A 0) = 0
      rw [map_zero]; rfl
    have := hcont.tendsto 0
    rwa [h0] at this
  have hQ1Impl := finSumFinEquivInProof_5 N ℓ T hT S ρ _ baseInProof_25 hA hD
  have hQ2Impl := finSumFinEquivInProof_5 N ℓ T hT S hVNotMem _ baseInProof_25 hA2 (hLz.eventually logHeightLeFinrank)
  refine ⟨r', lp, hlpImpl, Af, a, U, hinj, fun q hq => (hU q hq).2, ?_⟩
  filter_upwards [hQ1Impl, hQ2Impl] with m h1 h2 x hx
  filter_upwards [h1 x hx, h2 x hx] with y hy1 hy2
  have hL : laurentSeries (hVNotMem.arg m y) = (ρ.lam m, lp m, tendstoGtCoeff s (A y.1), ρ.isUnitIffEval m y.2) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    · exact Fin.append_left (ρ.lam m) (lp m) i
    · exact Fin.append_right (ρ.lam m) (lp m) i
  rw [hL] at hy2
  have hy3Impl := hy2 (hrel m y.2)
  rw [hy1]
  change complexInProof_23 (ρ.lam m, ρ.isUnitIffEval m y.2, A.symm (matrixEqEval s (A y.1))) = _
  rw [← difPosIfNegEq]
  exact hy3Impl

end

end UnlikelyIntersections.F.MvPolynomialAevalCondition_39

namespace UnlikelyIntersections.F.MvPolynomialAevalCondition_39

noncomputable section

open Filter Topology UnlikelyIntersections.F

theorem existsTendstoFilter_2 (f : ℕ → ℂ) (h : ∀ᶠ m in filterInProof_5, ‖f m‖ ≤ 1) : ∃ c, Tendsto f filterInProof_5 (𝓝 c) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hle : ((Ultrafilter.map f (Filter.hyperfilter ℕ) : Ultrafilter ℂ) : Filter ℂ) ≤
      𝓟 (Metric.closedBall (0 : ℂ) 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact h.mono fun m hm => by simpa using hm
  obtain ⟨c, -, hc⟩ := hK.ultrafilter_le_nhds _ hle
  exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩

theorem expLePow_20 {T : ℕ → ℝ} (hT : Tendsto T filterInProof_5 atTop) (C : ℝ) :
    ∀ᶠ m in filterInProof_5, Real.exp (-submoduleInProof_23 T m) ≤ T m ^ (-C) := by
  filter_upwards [hT.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hT).eventually_ge_atTop (max C 0)] with m hTm hl
  simp only [Function.comp_apply] at hl
  rw [Real.rpow_def_of_pos hTm, Real.exp_le_exp, submoduleInProof_23]
  have h1 : C ≤ Real.log (T m) := le_trans (le_max_left _ _) hl
  have h2 : 0 ≤ Real.log (T m) := le_trans (le_max_right _ _) hl
  nlinarith

theorem cardEqSum_4 {β : Type} (Af : Finset β) (f : β → ℂ) :
    ∑ i : Fin Af.card, f ((Af.equivFin.symm i).1) = ∑ q ∈ Af, f q := by
  rw [← Finset.sum_coe_sort Af f]
  exact Equiv.sum_comp Af.equivFin.symm (fun x => f x.1)

theorem sumIdentity_449 {ℓ : ℕ} (realInProof_50 hPowEqMulLeMulLeft : Fin ℓ → ℚ) (E : Fin ℓ → ℂ) :
    ∑ l, (((realInProof_50 - hPowEqMulLeMulLeft) l : ℚ) : ℂ) * E l = ∑ l, ((realInProof_50 l : ℚ) : ℂ) * E l - ∑ l, ((hPowEqMulLeMulLeft l : ℚ) : ℂ) * E l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply, Rat.cast_sub]; ring

theorem monoIdentity_14 {ℓ : ℕ} (ρ : IdealIndRenameBindData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β hValuePos_27 : Fin ρ.p →₀ ℕ) (a a0 : ℂ)
    (ha0 : a0 ≠ 0) :
    (a / a0) * (mono (ρ.c m) β / mono (ρ.c m) hValuePos_27) *
        eeImpl (∑ l, (((zilberPinkHeightsIdentity ρ.κ β - zilberPinkHeightsIdentity ρ.κ hValuePos_27) l : ℚ) : ℂ) * E l) =
      a * mono (ρ.isUnitIffEval m E) β / (a0 * mono (ρ.isUnitIffEval m E) hValuePos_27) := by
  rw [sumIdentity_449, subIdentity_250, monoIdentity_16, monoIdentity_16]
  have h1 := monoNeZero (ρ.algebraMapDistinct_2 m) hValuePos_27
  have h2 := inrNeZero (∑ i, ((zilberPinkHeightsIdentity ρ.κ hValuePos_27 i : ℚ) : ℂ) * E i)
  field_simp

theorem subNeZeroFilterUpwards {N ℓ : ℕ} {T : ℕ → ℝ} {S : SequenceOfBlowups_2 N ℓ} (ρ : IdealIndRenameBindData ℓ) (α α0 : ℕ → ℂ)
    (β hValuePos_27 : Fin ρ.p →₀ ℕ) (hk : zilberPinkHeightsIdentity ρ.κ β ≠ zilberPinkHeightsIdentity ρ.κ hValuePos_27) (hα : ∀ᶠ m in filterInProof_5, α m ≠ 0)
    (hα0 : ∀ᶠ m in filterInProof_5, α0 m ≠ 0)
    (h1 : subringInProof_3 S (fun m x => ‖α m‖ * ‖mono (ρ.isUnitIffEval m x.2) β‖ ≤ ‖α0 m‖ * ‖mono (ρ.isUnitIffEval m x.2) hValuePos_27‖))
    (h2 : subringInProof_3 S (fun m x => Real.exp (-submoduleInProof_23 T m) * (‖α0 m‖ * ‖mono (ρ.isUnitIffEval m x.2) hValuePos_27‖) ≤
      ‖α m‖ * ‖mono (ρ.isUnitIffEval m x.2) β‖)) : FilterSubmoduleCondition T S := by
  refine ⟨zilberPinkHeightsIdentity ρ.κ β - zilberPinkHeightsIdentity ρ.κ hValuePos_27, sub_ne_zero.mpr hk, ?_⟩
  filter_upwards [hα, hα0, h1, h2] with m ha ha0 hm1 hm2Impl
  set K1 := ‖α m‖ * ‖mono (ρ.c m) β‖ with hK1
  set K0 := ‖α0 m‖ * ‖mono (ρ.c m) hValuePos_27‖ with hK0
  have hK1Nonneg : 0 < K1 := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr (monoNeZero (ρ.algebraMapDistinct_2 m) β))
  have hMulPosIdentity_10 : 0 < K0 := mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (monoNeZero (ρ.algebraMapDistinct_2 m) hValuePos_27))
  refine ⟨(Real.log K1 - Real.log K0) / (2 * Real.pi), fun x hx => ?_⟩
  have e1 : ‖α m‖ * ‖mono (ρ.isUnitIffEval m x.2) β‖ =
      K1 * Real.exp (-(2 * Real.pi * (∑ i, ((zilberPinkHeightsIdentity ρ.κ β i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [monoIdentity_16, norm_mul, normEqExp, hK1]; ring
  have e0 : ‖α0 m‖ * ‖mono (ρ.isUnitIffEval m x.2) hValuePos_27‖ =
      K0 * Real.exp (-(2 * Real.pi * (∑ i, ((zilberPinkHeightsIdentity ρ.κ hValuePos_27 i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [monoIdentity_16, norm_mul, normEqExp, hK0]; ring
  have hArg_7 := hm1 x hx
  have hArg_6 := hm2Impl x hx
  rw [e1, e0] at hArg_7 hArg_6
  set D1 := (∑ i, ((zilberPinkHeightsIdentity ρ.κ β i : ℚ) : ℂ) * x.2 i).im
  set D0Impl := (∑ i, ((zilberPinkHeightsIdentity ρ.κ hValuePos_27 i : ℚ) : ℂ) * x.2 i).im
  have hD : (∑ i, (((zilberPinkHeightsIdentity ρ.κ β - zilberPinkHeightsIdentity ρ.κ hValuePos_27) i : ℚ) : ℂ) * x.2 i).im = D1 - D0Impl := by
    rw [sumIdentity_449, Complex.sub_im]
  rw [hD]
  have l1 := Real.log_le_log (mul_pos hK1Nonneg (Real.exp_pos _)) hArg_7
  have l2Impl := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos hMulPosIdentity_10 (Real.exp_pos _))) hArg_6
  rw [Real.log_mul hK1Nonneg.ne' (Real.exp_pos _).ne', Real.log_mul hMulPosIdentity_10.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hMulPosIdentity_10 (Real.exp_pos _)).ne',
    Real.log_mul hMulPosIdentity_10.ne' (Real.exp_pos _).ne', Real.log_mul hK1Nonneg.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp] at l2Impl
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hPiPosIdentity : 0 < 2 * Real.pi := by linarith
  have hAddLeL : 0 ≤ submoduleInProof_23 T m := by unfold submoduleInProof_23; positivity
  have hc : (Real.log K1 - Real.log K0) / (2 * Real.pi) * (2 * Real.pi) =
      Real.log K1 - Real.log K0 := div_mul_cancel₀ _ hPiPosIdentity.ne'
  set c := (Real.log K1 - Real.log K0) / (2 * Real.pi)
  have h3 : 0 ≤ D1 - D0Impl - c := by nlinarith
  have h4 : (D1 - D0Impl - c) * (2 * Real.pi) ≤ submoduleInProof_23 T m := by nlinarith
  rw [abs_le]
  constructor
  · linarith
  · nlinarith

end

end UnlikelyIntersections.F.MvPolynomialAevalCondition_39

namespace UnlikelyIntersections.F.MvPolynomialAevalCondition_39

noncomputable section

open Filter Topology UnlikelyIntersections.F

theorem castSuccBound (finSumFinEquivInProof_5 : TendstoFilterCondition_10) (argInProof_15 : TendstoFilterCondition_5) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T filterInProof_5 atTop)
    {S : SequenceOfBlowups_2 N ℓ} {π : IdealIndRenameBindData ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : ContainsSpecialLinearImpl T S) (baseInProof_25 : Base T S) (argInProof_13 : AnalyticAtSubringCondition T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : MvPolynomialInlCarrier A s Φ) (hz : subringInProof_3 S (fun m x => Φ (π.arg m x) = 0))
    {Y : Type} (subfieldInProof_4 : Finset ((Fin (N - s) →₀ ℕ) × Y)) (st : (Fin (N - s) →₀ ℕ) × Y → ℂ)
    (V : (Fin (N - s) →₀ ℕ) × Y → (Fin (N - s) → ℂ) → ℂ)
    (hV : ∀ q ∈ subfieldInProof_4, ContinuousAt (V q) 0 ∧ V q 0 = 1)
    (hinj : Set.InjOn Prod.fst (subfieldInProof_4 : Set ((Fin (N - s) →₀ ℕ) × Y)))
    (hst : ∃ q ∈ subfieldInProof_4, st q ≠ 0)
    (hLogBound_36 : ∀ (c : Fin (N - s) → ℂ) (u : ℂ),
      Φ (0, 0, u • A.symm (mvPolynomialIdentity_6 s c)) = ∑ q ∈ subfieldInProof_4, st q * mono (u • c) q.1 * V q (u • c)) :
    ∃ S' : SequenceOfBlowups_2 N ℓ, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ TowerConstantsImpl T S' (s + 1) := by
  classical
  let subfieldFilter_2 := subfieldInProof_4.filter (fun q => st q ≠ 0)
  have hAst : subfieldFilter_2.Nonempty := by
    obtain ⟨q, hq, h⟩ := hst; exact ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩⟩
  let d := subfieldFilter_2.inf' hAst (fun q => asIdealEqP q.1)
  have hdle : ∀ q ∈ subfieldInProof_4, st q ≠ 0 → d ≤ asIdealEqP q.1 := fun q hq h =>
    Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hq, h⟩)
  obtain ⟨qs, hExistsMemEqInf, hExistsMemEqInf_3⟩ := Finset.exists_mem_eq_inf' hAst (fun q => asIdealEqP q.1)
  have hSubfieldEqMemFilter : qs ∈ subfieldInProof_4 := (Finset.mem_filter.mp hExistsMemEqInf).1
  have hMemFilterDistinct_2 : st qs ≠ 0 := (Finset.mem_filter.mp hExistsMemEqInf).2
  let intermediateFieldAlgebraicNumbers_2 := subfieldInProof_4.filter (fun q => asIdealEqP q.1 = d)
  have hMemFilterIdentity_23 : qs ∈ intermediateFieldAlgebraicNumbers_2 := Finset.mem_filter.mpr ⟨hSubfieldEqMemFilter, hExistsMemEqInf_3.symm⟩
  let H : MvPolynomial (Fin (N - s)) ℂ := ∑ q ∈ intermediateFieldAlgebraicNumbers_2, MvPolynomial.monomial q.1 (st q)
  have hH : H ≠ 0 := by
    intro h
    have h1 := congrArg (fun q => q.coeff qs.1) h
    rw [MvPolynomial.coeff_zero] at h1
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h1
    rw [Finset.sum_eq_single_of_mem qs hMemFilterIdentity_23] at h1
    · rw [if_pos rfl] at h1; exact hMemFilterDistinct_2 h1
    · intro q hq hNeInProof
      rw [if_neg]
      intro he
      exact hNeInProof (hinj (Finset.mem_filter.mp hq).1 hSubfieldEqMemFilter he)
  have heval : ∀ c, MvPolynomial.eval c H = ∑ q ∈ intermediateFieldAlgebraicNumbers_2, st q * mono c q.1 := by
    intro c
    simp only [H, map_sum, MvPolynomial.eval_monomial]
    rfl
  let h : (Fin (N - s) → ℂ) → ℂ → ℂ := fun c u =>
    ∑ q ∈ subfieldInProof_4, st q * u ^ (asIdealEqP q.1 - d) * mono c q.1 * V q (u • c)
  have hgh : ∀ c u, Φ (0, 0, u • A.symm (mvPolynomialIdentity_6 s c)) = u ^ d * h c u := by
    intro c u
    rw [hLogBound_36, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [monoIdentity_15]
    by_cases hs0 : st q = 0
    · simp [hs0]
    · have hle := hdle q hq hs0
      have : u ^ asIdealEqP q.1 = u ^ d * u ^ (asIdealEqP q.1 - d) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [this]; ring
  have listHeightLog : ∀ c, h c 0 = MvPolynomial.eval c H := by
    intro c
    rw [heval]
    simp only [h, zero_smul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(hV q hq).2, mul_one]
    by_cases hq1Impl : asIdealEqP q.1 = d
    · rw [if_pos hq1Impl, hq1Impl, Nat.sub_self, pow_zero, mul_one]
    · rw [if_neg hq1Impl]
      by_cases hlt : asIdealEqP q.1 < d
      · have : st q = 0 := by
          by_contra hNeInProof; exact absurd (hdle q hq hNeInProof) (by omega)
        simp [this]
      · have : asIdealEqP q.1 - d ≠ 0 := by omega
        simp [zero_pow this]
  have hcont : ∀ c, ContinuousAt (h c) 0 := by
    intro c
    have : ∀ q ∈ subfieldInProof_4, ContinuousAt (fun u : ℂ => st q * u ^ (asIdealEqP q.1 - d) * mono c q.1 *
        V q (u • c)) 0 := by
      intro q hq
      have hsmImpl : ContinuousAt (fun u : ℂ => u • c) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      have hVc : ContinuousAt (fun u : ℂ => V q (u • c)) 0 :=
        ContinuousAt.comp_of_eq (hV q hq).1 hsmImpl (by simp)
      exact ((continuous_const.mul (continuous_pow _)).mul continuous_const).continuousAt.mul hVc
    exact tendsto_finsetSum subfieldInProof_4 this
  have hnz : ∀ c, MvPolynomial.eval c H ≠ 0 →
      ¬ (fun u : ℂ => Φ (0, 0, u • A.symm (mvPolynomialIdentity_6 s c))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    intro c hc logHeightLeFinrank
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), h c u ≠ 0 := (hcont c).eventually_ne (by rw [listHeightLog]; exact hc)
    have h2 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (Φ (0, 0, u • A.symm (mvPolynomialIdentity_6 s c)) = 0 ∧ h c u ≠ 0) ∧
        u ∈ ({0}ᶜ : Set ℂ) :=
      ((logHeightLeFinrank.and h1).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := h2.exists
    rw [hgh] at hu1
    rcases mul_eq_zero.mp hu1 with h3 | h3
    · have h4 := h3
      simp only [pow_eq_zero_iff', ne_eq] at h4
      exact (Set.mem_compl_singleton_iff.mp hu3) h4.1
    · exact hu2 h3
  have hexc : ∀ G : MvPolynomial (Fin (N - s)) ℂ, G ≠ 0 → ∃ c, MvPolynomial.eval c G ≠ 0 := by
    intro G hG
    by_contra hcon
    push Not at hcon
    exact hG (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rcases Nat.eq_zero_or_pos d with hd0Impl | hDPos
  · exfalso
    obtain ⟨c, hc⟩ := hexc H hH
    have h0 : Φ 0 ≠ 0 := by
      have e : (0 : π.W N) = (0, 0, (0 : ℂ) • A.symm (mvPolynomialIdentity_6 s c)) := by rw [zero_smul]; rfl
      rw [e, hgh, listHeightLog, hd0Impl, pow_zero, one_mul]; exact hc
    exact eventuallyNeAnd finSumFinEquivInProof_5 hT hB baseInProof_25 argInProof_13.2.1 hΦ.continuousAt h0 hz
  · have hq1Impl : qs.1 ≠ 0 := by
      intro he
      have : asIdealEqP qs.1 = 0 := by rw [he]; simp [asIdealEqP]
      omega
    obtain ⟨k, -⟩ := Finsupp.ne_iff.mp hq1Impl
    have hs : s < N := by have := k.isLt; omega
    let i0 : Fin (N - s) := ⟨0, by omega⟩
    have hMvPolynomialNeMulNeZero_2 : MvPolynomial.X i0 * H ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero i0) hH
    obtain ⟨c, hc⟩ := hexc _ hMvPolynomialNeMulNeZero_2
    rw [map_mul, MvPolynomial.eval_X] at hc
    have hc0 : c i0 ≠ 0 := left_ne_zero_of_mul hc
    have hCLeH : MvPolynomial.eval c H ≠ 0 := right_ne_zero_of_mul hc
    have hw0 : A (A.symm (mvPolynomialIdentity_6 s c)) ⟨s, hs⟩ ≠ 0 := by
      rw [LinearEquiv.apply_symm_apply]
      simp only [mvPolynomialIdentity_6, le_refl, dif_pos]
      convert hc0 using 2
      ext; simp [i0]
    have hw1 : ∀ i : Fin N, (i : ℕ) < s → A (A.symm (mvPolynomialIdentity_6 s c)) i = 0 := by
      intro i hi
      rw [LinearEquiv.apply_symm_apply]
      simp only [mvPolynomialIdentity_6]
      rw [dif_neg (by omega)]
    exact finish finSumFinEquivInProof_5 argInProof_15 hT hB baseInProof_25 argInProof_13 hΦ hD hz hs _ hw0 hw1 (hnz c hCLeH)

end

end UnlikelyIntersections.F.MvPolynomialAevalCondition_39

namespace UnlikelyIntersections.F.MvPolynomialAevalCondition_39

noncomputable section

open Filter Topology UnlikelyIntersections.F

theorem addBound_34 (finSumFinEquivInProof_5 : TendstoFilterCondition_10) (argInProof_15 : TendstoFilterCondition_5) (argInProof_19 : TendstoFilterCondition_14) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T filterInProof_5 atTop) {S : SequenceOfBlowups_2 N ℓ} {π : IdealIndRenameBindData ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {P : Fin s → π.W N → ℂ} {Φ : π.W N → ℂ} (hB : ContainsSpecialLinearImpl T S) (baseInProof_25 : Base T S)
    (argInProof_13 : AnalyticAtSubringCondition T S s π A P) (hz : subringInProof_3 S (fun m x => Φ (π.arg m x) = 0))
    {ρ : IdealIndRenameBindData ℓ} (argInProof_14 : DepSubmoduleSubgroupEquivDepData ρ π) (hA : IntegralIdentityLogCondition T ρ S) {r' : ℕ} {lp : ℕ → Fin r' → ℂ}
    (hlpImpl : Tendsto lp filterInProof_5 (𝓝 0)) {Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))}
    {a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ}
    {U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
      (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ}
    (hU : ∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1)
    (hID : subringInProof_3 S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (tendstoGtCoeff s (A y.1)) q.1 * mono (ρ.isUnitIffEval m y.2) q.2 *
        U q (ρ.lam m, lp m, tendstoGtCoeff s (A y.1), ρ.isUnitIffEval m y.2)))
    (expAevalIdentity : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) (hAfInclusion : expAevalIdentity ⊆ Af)
    (q0 : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)) (hq0Impl : q0 ∈ expAevalIdentity)
    (hLamMembership : ∀ᶠ m in filterInProof_5, ∀ q ∈ expAevalIdentity, a q (ρ.lam m, lp m) ≠ 0)
    (hAn : ∀ᶠ m in filterInProof_5, ∀ q ∈ Af, q ∉ expAevalIdentity → a q (ρ.lam m, lp m) = 0)
    (hmax : subringInProof_3 S (fun m x => ∀ q ∈ expAevalIdentity, ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.isUnitIffEval m x.2) q.2‖ ≤
      ‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.isUnitIffEval m x.2) q0.2‖))
    (finsuppSingle_53 : subringInProof_3 S (fun m x => ∀ q ∈ expAevalIdentity, q.2 ≠ q0.2 →
      ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.isUnitIffEval m x.2) q.2‖ <
        Real.exp (-submoduleInProof_23 T m) * (‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.isUnitIffEval m x.2) q0.2‖))) :
    ∃ S' : SequenceOfBlowups_2 N ℓ, ArgCondition_2 S' S ∧ ContainsSpecialLinearImpl T S' ∧ TowerConstantsImpl T S' (s + 1) := by
  classical
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let setInProof_19 := expAevalIdentity.filter (fun q => q.2 = q0.2)
  let filterInProof_56 := expAevalIdentity.filter (fun q => q.2 ≠ q0.2)
  have hNeInProof := filterInProof_21 hT hB
  let μ : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m =>
    if q ∈ setInProof_19 then α q m / α q0 m else 0
  have hbdImpl : ∀ q, ∀ᶠ m in filterInProof_5, ‖μ q m‖ ≤ 1 := by
    intro q
    by_cases hq : q ∈ setInProof_19
    · filter_upwards [hmax, hNeInProof, hLamMembership] with m hm hm2Impl hMBound
      obtain ⟨x, hx⟩ := hm2Impl
      have hqA := (Finset.mem_filter.mp hq).1
      have hq2Impl := (Finset.mem_filter.mp hq).2
      have h1 := hm x hx q hqA
      rw [hq2Impl] at h1
      have hM : 0 < ‖mono (ρ.isUnitIffEval m x.2) q0.2‖ := norm_pos_iff.mpr (monoNeZero (valueNeZero_556 ρ m _) _)
      have h2 : ‖α q m‖ ≤ ‖α q0 m‖ := le_of_mul_le_mul_right h1 hM
      simp only [μ, if_pos hq, norm_div]
      exact div_le_one_of_le₀ h2 (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun m => by simp [μ, if_neg hq]
  let st : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun q => (existsTendstoFilter_2 (μ q) (hbdImpl q)).choose
  have hst : ∀ q, Tendsto (μ q) filterInProof_5 (𝓝 (st q)) := fun q => (existsTendstoFilter_2 (μ q) (hbdImpl q)).choose_spec
  let K := Af.card
  let qq : Fin K → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) := fun i => (Af.equivFin.symm i).1
  have hqqImpl : ∀ i, qq i ∈ Af := fun i => (Af.equivFin.symm i).2
  let instNoIndexOfNat : ℕ → Fin K → ℂ := fun m i => μ (qq i) m - st (qq i)
  have hll : Tendsto instNoIndexOfNat filterInProof_5 (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    have := (hst (qq i)).sub_const (st (qq i))
    rwa [sub_self] at this
  let subringMvPolynomial_2 : ℕ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun m q =>
    if q ∈ filterInProof_56 then (if α q m ≠ 0 ∧ α q0 m ≠ 0 then
      (α q m / α q0 m) * (mono (ρ.c m) q.2 / mono (ρ.c m) q0.2) else 1)
    else ((Real.exp (-submoduleInProof_23 T m) : ℝ) : ℂ)
  let FractionRingMvPolynomialCarrier : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → Fin ℓ → ℚ := fun q =>
    if q ∈ filterInProof_56 then zilberPinkHeightsIdentity ρ.κ q.2 - zilberPinkHeightsIdentity ρ.κ q0.2 else 0
  have hCf : ∀ m q, subringMvPolynomial_2 m q ≠ 0 := by
    intro m q
    simp only [subringMvPolynomial_2]
    split_ifs with h1 h2
    · exact mul_ne_zero (div_ne_zero h2.1 h2.2)
        (div_ne_zero (monoNeZero (ρ.algebraMapDistinct_2 m) _) (monoNeZero (ρ.algebraMapDistinct_2 m) _))
    · exact one_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  let impCastHomEq := lamAppend_2 ρ r' lp hlpImpl
  let hPowEqOne_3 := lamAppend_2 impCastHomEq K instNoIndexOfNat hll
  let endRatFunc := lamAppend_6 hPowEqOne_3 K (fun m i => subringMvPolynomial_2 m (qq i)) (fun i => FractionRingMvPolynomialCarrier (qq i)) (fun m i => hCf m (qq i))
  have hsmImpl : ∀ C : ℝ, subringInProof_3 S (fun m x => ∀ i : Fin K,
      ‖subringMvPolynomial_2 m (qq i) * eeImpl (∑ l, ((FractionRingMvPolynomialCarrier (qq i) l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C)) := by
    intro C
    filter_upwards [finsuppSingle_53, hLamMembership, expLePow_20 hT C] with m hm hm2Impl hMBound x hx i
    by_cases hi : qq i ∈ filterInProof_56
    · have hqA := (Finset.mem_filter.mp hi).1
      have hq2Impl := (Finset.mem_filter.mp hi).2
      have ha := hm2Impl _ hqA
      have ha0 := hm2Impl _ hq0Impl
      have e : subringMvPolynomial_2 m (qq i) * eeImpl (∑ l, ((FractionRingMvPolynomialCarrier (qq i) l : ℚ) : ℂ) * x.2 l) =
          α (qq i) m * mono (ρ.isUnitIffEval m x.2) (qq i).2 / (α q0 m * mono (ρ.isUnitIffEval m x.2) q0.2) := by
        simp only [subringMvPolynomial_2, FractionRingMvPolynomialCarrier, if_pos hi]
        rw [if_pos (And.intro ha ha0)]
        exact monoIdentity_14 ρ m x.2 _ _ _ _ ha0
      rw [e, norm_div, norm_mul, norm_mul]
      have hden : 0 < ‖α q0 m‖ * ‖mono (ρ.isUnitIffEval m x.2) q0.2‖ :=
        mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (monoNeZero (valueNeZero_556 ρ m _) _))
      rw [div_le_iff₀ hden]
      exact (hm x hx _ hqA hq2Impl).le.trans (mul_le_mul_of_nonneg_right hMBound hden.le)
    · simp only [subringMvPolynomial_2, FractionRingMvPolynomialCarrier, if_neg hi, Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : ‖eeImpl 0‖ = 1 := by simp [eeImpl]
      rw [this, mul_one]; exact hMBound
  have hAF : IntegralIdentityLogCondition T endRatFunc S := lamAppend_5 K _ _ _ (lamAppend_4 K instNoIndexOfNat hll (lamAppend_4 r' lp hlpImpl hA)) hsmImpl
  have matrixInProof_11 : ∀ m (y : X N ℓ) (k : Fin ρ.r), (endRatFunc.arg m y).1 (Fin.castAdd K (Fin.castAdd r' k)) = ρ.lam m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (instNoIndexOfNat m) (Fin.castAdd K (Fin.castAdd r' k)) = _
    rw [Fin.append_left, Fin.append_left]
  have algebraMapInProof : ∀ m (y : X N ℓ) (k : Fin r'), (endRatFunc.arg m y).1 (Fin.castAdd K (Fin.natAdd ρ.r k)) = lp m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (instNoIndexOfNat m) (Fin.castAdd K (Fin.natAdd ρ.r k)) = _
    rw [Fin.append_left, Fin.append_right]
  have countableMvPolynomial : ∀ m (y : X N ℓ) (i : Fin K), (endRatFunc.arg m y).1 (Fin.natAdd (ρ.r + r') i) = instNoIndexOfNat m i := by
    intro m y i
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (instNoIndexOfNat m) (Fin.natAdd (ρ.r + r') i) = _
    rw [Fin.append_right]
  have cN : ∀ m (y : X N ℓ) (j : Fin ρ.p), (endRatFunc.arg m y).2.1 (Fin.castAdd K j) = ρ.isUnitIffEval m y.2 j := by
    intro m y j
    show (lamAppend_6 hPowEqOne_3 K _ _ _).isUnitIffEval m y.2 (Fin.castAdd K j) = _
    rw [lamAppendEqAppend_4]; exact Fin.append_left (hPowEqOne_3.isUnitIffEval m y.2) _ j
  have subalgebraMatrixOfReal : ∀ m (y : X N ℓ) (i : Fin K), (endRatFunc.arg m y).2.1 (Fin.natAdd ρ.p i) =
      subringMvPolynomial_2 m (qq i) * eeImpl (∑ l, ((FractionRingMvPolynomialCarrier (qq i) l : ℚ) : ℂ) * y.2 l) := by
    intro m y i
    show (lamAppend_6 hPowEqOne_3 K _ _ _).isUnitIffEval m y.2 (Fin.natAdd ρ.p i) = _
    rw [lamAppendEqAppend_4]; exact Fin.append_right (hPowEqOne_3.isUnitIffEval m y.2) _ i
  have hByIdentity_576 : DepSubmoduleSubgroupEquivDepData endRatFunc ρ := by
    refine ⟨fun z => (fun k => z.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun j => z.2 (Fin.castAdd K j)), ?_, rfl, ?_⟩
    · refine AnalyticAt.prod (analyticAtInProof_27 fun k => ?_) (analyticAtInProof_27 fun j => ?_)
      · exact analyticAtInProof_13 (E := (Fin endRatFunc.r → ℂ) × (Fin endRatFunc.p → ℂ))
          (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact analyticAtInProof_13 (E := (Fin endRatFunc.r → ℂ) × (Fin endRatFunc.p → ℂ))
          (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.snd ℂ _ _) 0
    · refine Filter.Eventually.of_forall fun m E => ?_
      refine Prod.ext (funext fun k => (matrixInProof_11 m (0, E) k).symm) (funext fun j => (cN m (0, E) j).symm)
  obtain ⟨P', hArg_24, -⟩ := argInProof_19 N ℓ T hT S s endRatFunc π A P argInProof_13 (analyticAtFilterUpwards ℓ endRatFunc ρ π hByIdentity_576 argInProof_14) hAF
  let adjoinRange_27 : Fin K → endRatFunc.W N → ℂ := fun i w =>
    if qq i ∈ setInProof_19 then st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i)
    else if qq i ∈ filterInProof_56 then w.2.1 (Fin.natAdd ρ.p i) else 0
  let isAlgebraicInProof_150 : endRatFunc.W N → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun k => w.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun k => w.1 (Fin.castAdd K (Fin.natAdd ρ.r k)), tendstoGtCoeff s (A w.2.2),
      fun j => w.2.1 (Fin.castAdd K j))
  let Φ' : endRatFunc.W N → ℂ := fun w =>
    ∑ i : Fin K, adjoinRange_27 i w * mono (tendstoGtCoeff s (A w.2.2)) (qq i).1 * U (qq i) (isAlgebraicInProof_150 w)
  have hRangeEqBy_6 : ∀ f : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ,
      ∑ i : Fin K, f (qq i) = ∑ q ∈ Af, f q := fun f => cardEqSum_4 Af f
  have hlinImpl : AnalyticAt ℂ isAlgebraicInProof_150 0 := by
    refine AnalyticAt.prod (analyticAtInProof_27 fun k => ?_) (AnalyticAt.prod (analyticAtInProof_27 fun k => ?_)
      (AnalyticAt.prod ?_ (analyticAtInProof_27 fun j => ?_)))
    · exact analyticAtInProof_13 (E := endRatFunc.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact analyticAtInProof_13 (E := endRatFunc.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.natAdd ρ.r k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact analyticAtInProof_13 (E := endRatFunc.W N)
        (toFunMapAdd_33 s ∘ₗ A.toLinearMap ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact analyticAtInProof_13 (E := endRatFunc.W N)
        (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
  have hArg_5 : isAlgebraicInProof_150 0 = 0 := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    show tendstoGtCoeff s (A 0) = 0
    rw [map_zero]; rfl
  have hPowLeQ_3 : ∀ i : Fin K, AnalyticAt ℂ (fun w => U (qq i) (isAlgebraicInProof_150 w)) 0 := fun i =>
    AnalyticAt.comp_of_eq (hU (qq i) (hqqImpl i)).1 hlinImpl hArg_5
  have hmono : ∀ α' : Fin (N - s) →₀ ℕ,
      AnalyticAt ℂ (fun w : endRatFunc.W N => mono (tendstoGtCoeff s (A w.2.2)) α') 0 := fun α' =>
    analyticAtGtMono (fun k => analyticAtInProof_13 (E := endRatFunc.W N) (LinearMap.proj k ∘ₗ toFunMapAdd_33 s ∘ₗ A.toLinearMap ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0) α'
  have hcoefImpl : ∀ i, AnalyticAt ℂ (adjoinRange_27 i) 0 := by
    intro i
    by_cases h1 : qq i ∈ setInProof_19
    · have : adjoinRange_27 i = fun w => st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i) := by
        funext w; simp only [adjoinRange_27, if_pos h1]
      rw [this]
      exact analyticAt_const.add (analyticAtInProof_13 (E := endRatFunc.W N)
        (LinearMap.proj (Fin.natAdd (ρ.r + r') i) ∘ₗ LinearMap.fst ℂ _ _) 0)
    · by_cases h2 : qq i ∈ filterInProof_56
      · have : adjoinRange_27 i = fun w => w.2.1 (Fin.natAdd ρ.p i) := by
          funext w; simp only [adjoinRange_27, if_neg h1, if_pos h2]
        rw [this]
        exact analyticAtInProof_13 (E := endRatFunc.W N)
          (LinearMap.proj (Fin.natAdd ρ.p i) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
      · have : adjoinRange_27 i = fun _ => 0 := by
          funext w; simp only [adjoinRange_27, if_neg h1, if_neg h2]
        rw [this]; exact analyticAt_const
  have hAnalyticAtIdentity_30 : AnalyticAt ℂ Φ' 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => ((hcoefImpl i).mul (hmono _)).mul (hPowLeQ_3 i)
  have hByIdentity_831 : MvPolynomialInlCarrier A s Φ' := by
    refine Filter.Eventually.of_forall fun w => ?_
    show Φ' w = Φ' (w.1, w.2.1, A.symm (matrixEqEval s (A w.2.2)))
    simp only [Φ', isAlgebraicInProof_150, adjoinRange_27, LinearEquiv.apply_symm_apply, argEq_2]
  have hSubringGt : subringInProof_3 S (fun m x => ∀ᶠ y in 𝓝 x,
      Φ (π.arg m y) = α q0 m * mono (ρ.isUnitIffEval m y.2) q0.2 * Φ' (endRatFunc.arg m y)) := by
    filter_upwards [hID, hLamMembership, hAn] with m hm hm1 hm2Impl x hx
    filter_upwards [hm x hx] with y hy
    rw [hy]
    have hArgEqLam : isAlgebraicInProof_150 (endRatFunc.arg m y) = (ρ.lam m, lp m, tendstoGtCoeff s (A y.1), ρ.isUnitIffEval m y.2) :=
      Prod.ext (funext fun k => matrixInProof_11 m y k) (Prod.ext (funext fun k => algebraMapInProof m y k)
        (Prod.ext rfl (funext fun j => cN m y j)))
    have hArgIdentity_5 : ∀ i, adjoinRange_27 i (endRatFunc.arg m y) = (if qq i ∈ setInProof_19 then μ (qq i) m else
        if qq i ∈ filterInProof_56 then subringMvPolynomial_2 m (qq i) * eeImpl (∑ l, ((FractionRingMvPolynomialCarrier (qq i) l : ℚ) : ℂ) * y.2 l) else 0) := by
      intro i
      simp only [adjoinRange_27, countableMvPolynomial, subalgebraMatrixOfReal, instNoIndexOfNat]
      split_ifs <;> ring
    show _ = _ * ∑ i : Fin K, adjoinRange_27 i (endRatFunc.arg m y) * mono (tendstoGtCoeff s (A y.1)) (qq i).1 *
      U (qq i) (isAlgebraicInProof_150 (endRatFunc.arg m y))
    simp only [hArgIdentity_5, hArgEqLam]
    rw [← hRangeEqBy_6, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha0 := hm1 q0 hq0Impl
    have hM0Impl : mono (ρ.isUnitIffEval m y.2) q0.2 ≠ 0 := monoNeZero (valueNeZero_556 ρ m _) _
    by_cases h1 : qq i ∈ setInProof_19
    · have hq2Impl := (Finset.mem_filter.mp h1).2
      simp only [μ, α, if_pos h1]
      rw [hq2Impl]
      field_simp
    · by_cases h2 : qq i ∈ filterInProof_56
      · have hqA := (Finset.mem_filter.mp h2).1
        have ha := hm1 _ hqA
        simp only [if_neg h1, if_pos h2]
        have e : subringMvPolynomial_2 m (qq i) * eeImpl (∑ l, ((FractionRingMvPolynomialCarrier (qq i) l : ℚ) : ℂ) * y.2 l) =
            α (qq i) m * mono (ρ.isUnitIffEval m y.2) (qq i).2 / (α q0 m * mono (ρ.isUnitIffEval m y.2) q0.2) := by
          simp only [subringMvPolynomial_2, FractionRingMvPolynomialCarrier, if_pos h2]
          rw [if_pos (And.intro ha ha0)]
          exact monoIdentity_14 ρ m y.2 _ _ _ _ ha0
        rw [e]
        simp only [α]
        field_simp
      · have hnA : qq i ∉ expAevalIdentity := by
          intro hA'
          by_cases h3 : (qq i).2 = q0.2
          · exact h1 (Finset.mem_filter.mpr ⟨hA', h3⟩)
          · exact h2 (Finset.mem_filter.mpr ⟨hA', h3⟩)
        have h0 := hm2Impl _ (hqqImpl i) hnA
        simp only [if_neg h1, if_neg h2]
        show a (qq i) (ρ.lam m, lp m) * _ * _ * _ = _
        rw [h0]; ring
  have hzero' : subringInProof_3 S (fun m x => Φ' (endRatFunc.arg m x) = 0) := by
    filter_upwards [hSubringGt, hz, hLamMembership] with m h1 h2 h3 x hx
    have e := (h1 x hx).self_of_nhds
    rw [h2 x hx] at e
    have hne0 : α q0 m * mono (ρ.isUnitIffEval m x.2) q0.2 ≠ 0 :=
      mul_ne_zero (h3 q0 hq0Impl) (monoNeZero (valueNeZero_556 ρ m _) _)
    exact (mul_eq_zero.mp e.symm).resolve_left hne0
  have hFilterIdentity_26 : Af.filter (fun q => q ∈ setInProof_19) = setInProof_19 := by
    rw [Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ((Finset.filter_subset _ _).trans hAfInclusion)]
  have hLogBound_36 : ∀ (c : Fin (N - s) → ℂ) (u : ℂ), Φ' (0, 0, u • A.symm (mvPolynomialIdentity_6 s c)) =
      ∑ q ∈ setInProof_19, st q * mono (u • c) q.1 * U q (0, 0, u • c, 0) := by
    intro c u
    have htlImpl : tendstoGtCoeff s (A (u • A.symm (mvPolynomialIdentity_6 s c))) = u • c := by
      rw [map_smul, LinearEquiv.apply_symm_apply, argEq_3, cIdentity_81]
    have hArg : isAlgebraicInProof_150 (0, 0, u • A.symm (mvPolynomialIdentity_6 s c)) = (0, 0, u • c, 0) := by
      show ((fun k => (0 : Fin endRatFunc.r → ℂ) (Fin.castAdd K (Fin.castAdd r' k)),
        fun k => (0 : Fin endRatFunc.r → ℂ) (Fin.castAdd K (Fin.natAdd ρ.r k)),
        tendstoGtCoeff s (A (u • A.symm (mvPolynomialIdentity_6 s c))), fun j => (0 : Fin endRatFunc.p → ℂ) (Fin.castAdd K j))) = _
      rw [htlImpl]; rfl
    have hz1Impl : ∀ j, ((0, 0, u • A.symm (mvPolynomialIdentity_6 s c)) : endRatFunc.W N).1 j = 0 := fun j => rfl
    have hz2 : ∀ j, ((0, 0, u • A.symm (mvPolynomialIdentity_6 s c)) : endRatFunc.W N).2.1 j = 0 := fun j => rfl
    rw [← hFilterIdentity_26, Finset.sum_filter, ← hRangeEqBy_6]
    show ∑ i : Fin K, adjoinRange_27 i (0, 0, u • A.symm (mvPolynomialIdentity_6 s c)) *
      mono (tendstoGtCoeff s (A (u • A.symm (mvPolynomialIdentity_6 s c)))) (qq i).1 * U (qq i) (isAlgebraicInProof_150 (0, 0, u • A.symm (mvPolynomialIdentity_6 s c))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [htlImpl, hArg]
    by_cases h1 : qq i ∈ setInProof_19
    · simp only [adjoinRange_27, if_pos h1]
      change (st (qq i) + 0) * _ * _ = _
      rw [add_zero]
    · by_cases h2 : qq i ∈ filterInProof_56
      · simp only [adjoinRange_27, if_neg h1, if_pos h2]
        change (0 : ℂ) * _ * _ = _
        rw [zero_mul, zero_mul]
      · simp only [adjoinRange_27, if_neg h1, if_neg h2, zero_mul]
  have hV : ∀ q ∈ setInProof_19, ContinuousAt (fun t : Fin (N - s) → ℂ => U q (0, 0, t, 0)) 0 ∧
      U q (0, 0, 0, 0) = 1 := by
    intro q hq
    have hMemFilterIdentity_33 : q ∈ Af := hAfInclusion (Finset.mem_filter.mp hq).1
    have hc : Continuous (fun t : Fin (N - s) → ℂ =>
        ((0 : Fin ρ.r → ℂ), (0 : Fin r' → ℂ), t, (0 : Fin ρ.p → ℂ))) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact ⟨ContinuousAt.comp_of_eq (hU q hMemFilterIdentity_33).1.continuousAt hc.continuousAt rfl, (hU q hMemFilterIdentity_33).2⟩
  have hinj : Set.InjOn Prod.fst (setInProof_19 : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) := by
    intro q hq q' hq' h
    exact Prod.ext h ((Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2.symm)
  have hMemFilterIdentity_29 : q0 ∈ setInProof_19 := Finset.mem_filter.mpr ⟨hq0Impl, rfl⟩
  have hLeMinIdentity : st q0 = 1 := by
    have h1 : μ q0 =ᶠ[filterInProof_5] fun _ => (1 : ℂ) := by
      filter_upwards [hLamMembership] with m hm
      simp only [μ, if_pos hMemFilterIdentity_29]
      exact div_self (hm q0 hq0Impl)
    exact tendsto_nhds_unique (hst q0) (tendsto_const_nhds.congr' h1.symm)
  exact castSuccBound finSumFinEquivInProof_5 argInProof_15 hT hB baseInProof_25 hArg_24 hAnalyticAtIdentity_30 hByIdentity_831 hzero' setInProof_19 st
    (fun q t => U q (0, 0, t, 0)) hV hinj ⟨q0, hMemFilterIdentity_29, by rw [hLeMinIdentity]; exact one_ne_zero⟩ hLogBound_36

end

end UnlikelyIntersections.F.MvPolynomialAevalCondition_39

namespace UnlikelyIntersections.F

noncomputable section

open Filter Topology UnlikelyIntersections.F.MvPolynomialAevalCondition_39

theorem subgroupOfOfFiniteMap (hMap_2 : NumberFieldLamCondition) (finSumFinEquivInProof_5 : TendstoFilterCondition_10) (argInProof_19 : TendstoFilterCondition_14) (argInProof_18 : TendstoFilterCondition_13) (argInProof_15 : TendstoFilterCondition_5) : SubgroupFiniteIndexCondition := by
  intro argInProof_16 N ℓ s T hT S π A P Φ hB baseInProof_25 argInProof_13 hΦ hD hdiscInProof_2
  classical
  obtain ⟨-, argInProof_21, -, -⟩ := argInProof_16
  obtain ⟨ρ, complexInProof_23, x0, argInProof_14, hA, castAddCard, hD1, hArg_12, hx0, hγ⟩ :=
    tendstoDistinct hMap_2 argInProof_18 hT hB argInProof_13.2.1 hΦ hD
  obtain ⟨r', lp, hlpImpl, Af, a, U, hinj, hU, hArg_9⟩ := sMemEval finSumFinEquivInProof_5 argInProof_21 hT baseInProof_25 hA castAddCard hD1 x0 hx0 hγ
  have hID : subringInProof_3 S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (tendstoGtCoeff s (A y.1)) q.1 * mono (ρ.isUnitIffEval m y.2) q.2 *
        U q (ρ.lam m, lp m, tendstoGtCoeff s (A y.1), ρ.isUnitIffEval m y.2)) := by
    filter_upwards [hArg_9] with m hm x hx
    filter_upwards [hm x hx] with y hy
    rw [← hArg_12]; exact hy
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let expAevalIdentity := Af.filter (fun q => ∀ᶠ m in filterInProof_5, α q m ≠ 0)
  have hLamMembership : ∀ᶠ m in filterInProof_5, ∀ q ∈ expAevalIdentity, α q m ≠ 0 :=
    (Filter.eventually_all_finset expAevalIdentity).mpr fun q hq => (Finset.mem_filter.mp hq).2
  have hAn : ∀ᶠ m in filterInProof_5, ∀ q ∈ Af, q ∉ expAevalIdentity → α q m = 0 := by
    refine (Filter.eventually_all_finset Af).mpr fun q hq => ?_
    by_cases h : q ∈ expAevalIdentity
    · exact Filter.Eventually.of_forall fun m h' => absurd h h'
    · have h2 : ¬ ∀ᶠ m in filterInProof_5, α q m ≠ 0 := fun h3 => h (Finset.mem_filter.mpr ⟨hq, h3⟩)
      have h4 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), ¬ (α q m ≠ 0) :=
        Ultrafilter.eventually_not.mpr h2
      exact h4.mono fun m hm _ => not_not.mp hm
  have hByIdentity_832 : expAevalIdentity.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hallImpl : ∀ᶠ m in filterInProof_5, ∀ q ∈ Af, α q m = 0 :=
      hAn.mono fun m hm q hq => hm q hq (by rw [hE]; exact Finset.notMem_empty q)
    obtain ⟨m, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((hdiscInProof_2.and hID).and hallImpl).and (filterInProof_21 hT hB)).exists
    obtain ⟨x, hx⟩ := h4
    obtain ⟨y, hy1, hy2⟩ := ((h1 x hx).2.and_eventually (h2 x hx)).exists
    apply hy1
    rw [hy2]
    refine Finset.sum_eq_zero fun q hq => ?_
    have := h3 q hq
    simp only [α] at this
    rw [this, zero_mul, zero_mul, zero_mul]
  let σ : ℕ → X N ℓ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℝ := fun m x q =>
    ‖α q m‖ * ‖mono (ρ.isUnitIffEval m x.2) q.2‖
  let hcoordEach : {q // q ∈ expAevalIdentity} → SequenceOfBlowups_2 N ℓ := fun i m =>
    (S m).filter (fun x => ∀ q ∈ expAevalIdentity, σ m x q ≤ σ m x i.1)
  have hHcoordEachEqFilter : ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, ∃ i, x ∈ hcoordEach i m := Filter.Eventually.of_forall fun m x hx => by
    obtain ⟨q0, hq0Impl, hmax⟩ := Finset.exists_max_image expAevalIdentity (σ m x) hByIdentity_832
    exact ⟨⟨q0, hq0Impl⟩, Finset.mem_filter.mpr ⟨hx, hmax⟩⟩
  obtain ⟨⟨q0, hq0Impl⟩, S1, hS1, hB1, hHcoordEach_2⟩ := argInProof_15 (X N ℓ) T hT S {q // q ∈ expAevalIdentity} hcoordEach hB hHcoordEachEqFilter
  have hMaxEqLeTrans_2 : subringInProof_3 S1 (fun m x => ∀ q ∈ expAevalIdentity, σ m x q ≤ σ m x q0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (hHcoordEach_2 m hx)).2
  let sequenceOfBlowups_4 : Option {q // q ∈ expAevalIdentity} → SequenceOfBlowups_2 N ℓ := fun o m => match o with
    | none => (S1 m).filter (fun x => ∀ q ∈ expAevalIdentity, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-submoduleInProof_23 T m) * σ m x q0)
    | some i => (S1 m).filter (fun x => i.1.2 ≠ q0.2 ∧
        Real.exp (-submoduleInProof_23 T m) * σ m x q0 ≤ σ m x i.1)
  have hAddIdentity_124 : ∀ᶠ m in filterInProof_5, ∀ x ∈ S1 m, ∃ o, x ∈ sequenceOfBlowups_4 o m :=
    Filter.Eventually.of_forall fun m x hx => by
      by_cases h : ∃ q ∈ expAevalIdentity, q.2 ≠ q0.2 ∧ Real.exp (-submoduleInProof_23 T m) * σ m x q0 ≤ σ m x q
      · obtain ⟨q, hq, h1, h2⟩ := h
        exact ⟨some ⟨q, hq⟩, Finset.mem_filter.mpr ⟨hx, h1, h2⟩⟩
      · refine ⟨none, Finset.mem_filter.mpr ⟨hx, fun q hq h2 => ?_⟩⟩
        by_contra h3
        exact h ⟨q, hq, h2, not_lt.mp h3⟩
  obtain ⟨o, S2Impl, hS2, hB2, hArg_21⟩ := argInProof_15 (X N ℓ) T hT S1 (Option {q // q ∈ expAevalIdentity}) sequenceOfBlowups_4 hB1 hAddIdentity_124
  have hsub : ArgCondition_2 S2Impl S := fun m => (hS2 m).trans (hS1 m)
  cases o with
  | some i =>
    refine ⟨S2Impl, hsub, hB2, Or.inl ?_⟩
    have hi : subringInProof_3 S2Impl (fun m x => i.1.2 ≠ q0.2 ∧ Real.exp (-submoduleInProof_23 T m) * σ m x q0 ≤ σ m x i.1) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (hArg_21 m hx)).2
    have hne2 : i.1.2 ≠ q0.2 := by
      obtain ⟨m, hm⟩ := (filterInProof_21 hT hB2).exists
      obtain ⟨x, hx⟩ := hm
      exact (Finset.mem_filter.mp (hArg_21 m hx)).2.1
    have hk : zilberPinkHeightsIdentity ρ.κ i.1.2 ≠ zilberPinkHeightsIdentity ρ.κ q0.2 := fun heq =>
      hne2 (hinj ⟨i.1, (Finset.filter_subset _ Af) i.2, rfl⟩ ⟨q0, (Finset.filter_subset _ Af) hq0Impl, rfl⟩ heq)
    exact subNeZeroFilterUpwards ρ (α i.1) (α q0) i.1.2 q0.2 hk (hLamMembership.mono fun m hm => hm _ i.2)
      (hLamMembership.mono fun m hm => hm _ hq0Impl)
      (subringInProof_65 (subringInProof_58 hMaxEqLeTrans_2 hS2) fun m x h => h _ i.2)
      (subringInProof_65 hi fun m x h => h.2)
  | none =>
    have finsuppSingle_53 : subringInProof_3 S2Impl (fun m x => ∀ q ∈ expAevalIdentity, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-submoduleInProof_23 T m) * σ m x q0) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (hArg_21 m hx)).2
    obtain ⟨η, hη, hToContinuousLinearMap⟩ := baseInProof_25
    have hSubringIdentity_38 : AnalyticAtSubringCondition T S2Impl s π A P := ⟨argInProof_13.1, fun C => subringInProof_58 (argInProof_13.2.1 C) hsub,
      fun j => ⟨(argInProof_13.2.2 j).1, (argInProof_13.2.2 j).2.1, (argInProof_13.2.2 j).2.2.1,
        subringInProof_58 (argInProof_13.2.2 j).2.2.2 hsub⟩⟩
    obtain ⟨NumberFieldIndepConditionCondition, h3, frameInProof_3, coefficientNormMvPolynomial⟩ := addBound_34 finSumFinEquivInProof_5 argInProof_15 argInProof_19 hT hB2 ⟨η, hη, subringInProof_58 hToContinuousLinearMap hsub⟩ hSubringIdentity_38
      (subringInProof_65 (subringInProof_58 hdiscInProof_2 hsub) fun m x h => h.1) argInProof_14 (fun C => subringInProof_58 (hA C) hsub) hlpImpl hU
      (subringInProof_58 hID hsub) expAevalIdentity (Finset.filter_subset _ _) q0 hq0Impl hLamMembership hAn (subringInProof_58 hMaxEqLeTrans_2 hS2) finsuppSingle_53
    exact ⟨NumberFieldIndepConditionCondition, fun m => (h3 m).trans (hsub m), frameInProof_3, Or.inr coefficientNormMvPolynomial⟩

end

end UnlikelyIntersections.F
