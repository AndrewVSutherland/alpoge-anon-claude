import P.EllipticTranscendence.NonstandardPointCounting.AnalyticAtBase

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.F.IsOpenAnalyticAtNormMkTheory

noncomputable section

open Filter Topology UnlikelyIntersections.F

theorem existsLimSig (ρ : ℕ → ℂ) (h : ∀ᶠ m in filterInProof_5, ‖ρ m‖ ≤ 1) : ∃ st : ℂ, Tendsto ρ filterInProof_5 (𝓝 st) := by
  obtain ⟨st, -, hst⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds
    (Ultrafilter.map ρ (Filter.hyperfilter ℕ)) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      filter_upwards [h] with m hm
      simpa [Metric.mem_closedBall, dist_zero_right] using hm)
  refine ⟨st, ?_⟩
  rw [Ultrafilter.coe_map] at hst
  exact hst

def valuationBound_7 (ℓ : ℕ) : IdealIndRenameBindData ℓ where
  r := 0
  p := 0
  lam := fun _ => 0
  c := fun _ => Fin.elim0
  κ := Fin.elim0
  algebraMapDistinct_2 := fun _ j => j.elim0
  tendstoGtLam_3 := tendsto_const_nhds

theorem valuationBound_81 {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T filterInProof_5 atTop) (S : SequenceOfBlowups_2 N ℓ) :
    IntegralIdentityLogCondition T (valuationBound_7 ℓ) S := by
  intro C
  filter_upwards [hT.eventually_ge_atTop 0] with m hm x _
  exact (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hm _)).2 fun j => j.elim0

def linearMapToContinuousLinearMap {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (N : ℕ) (i : Fin N) : π.W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.2.2 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def elimBound_2 {ℓ : ℕ} (π₁ π₂ : IdealIndRenameBindData ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ filterInProof_5 (𝓝 0)) : IdealIndRenameBindData ℓ where
  r := π₁.r + π₂.r + 1
  p := π₁.p + π₂.p
  lam m := Fin.append (Fin.append (π₁.lam m) (π₂.lam m)) (fun _ => μ m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  algebraMapDistinct_2 m j := by
    induction j using Fin.addCases with
    | left i => simpa [Fin.append_left] using π₁.algebraMapDistinct_2 m i
    | right i => simpa [Fin.append_right] using π₂.algebraMapDistinct_2 m i
  tendstoGtLam_3 := by
    rw [tendsto_pi_nhds]
    intro i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simpa [Fin.append_left] using tendsto_pi_nhds.1 π₁.tendstoGtLam_3 i
      | right i => simpa [Fin.append_left, Fin.append_right] using tendsto_pi_nhds.1 π₂.tendstoGtLam_3 i
    | right i => simpa [Fin.append_right] using hμ

section join

variable {N ℓ : ℕ} (π₁ π₂ : IdealIndRenameBindData ℓ) (μ : ℕ → ℂ) (hμ : Tendsto μ filterInProof_5 (𝓝 0))

theorem elimBoundIdentity_24 (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (elimBound_2 π₁ π₂ μ hμ).isUnitIffEval m E (Fin.castAdd π₂.p j) = π₁.isUnitIffEval m E j := by
  simp [IdealIndRenameBindData.isUnitIffEval, elimBound_2, Fin.append_left]

theorem elimBoundIdentity_25 (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (elimBound_2 π₁ π₂ μ hμ).isUnitIffEval m E (Fin.natAdd π₁.p j) = π₂.isUnitIffEval m E j := by
  simp [IdealIndRenameBindData.isUnitIffEval, elimBound_2, Fin.append_right]

theorem elimBound_19 (T : ℕ → ℝ) (S : SequenceOfBlowups_2 N ℓ) (h₁ : IntegralIdentityLogCondition T π₁ S) (h₂ : IntegralIdentityLogCondition T π₂ S) :
    IntegralIdentityLogCondition T (elimBound_2 π₁ π₂ μ hμ) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have a := hm₁ x hx
  have b := hm₂ x hx
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans a)).2 fun j => ?_
  induction j using Fin.addCases with
  | left j => rw [elimBoundIdentity_24]; exact (norm_le_pi_norm _ j).trans a
  | right j => rw [elimBoundIdentity_25]; exact (norm_le_pi_norm _ j).trans b

def elimBound_13 : (elimBound_2 π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.castAdd π₂.r i)),
        fun j => w.2.1 (Fin.castAdd π₂.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def elimBound_16 : (elimBound_2 π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (fun i => w.1 (Fin.castAdd 1 (Fin.natAdd π₁.r i)),
        fun j => w.2.1 (Fin.natAdd π₁.p j), w.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def elimBound_11 : (elimBound_2 π₁ π₂ μ hμ).W N →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => w.1 (Fin.natAdd (π₁.r + π₂.r) (0 : Fin 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem elimBoundEqArg (m : ℕ) (y : X N ℓ) :
    elimBound_13 π₁ π₂ μ hμ ((elimBound_2 π₁ π₂ μ hμ).arg m y) = π₁.arg m y := by
  simp only [elimBound_13, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, IdealIndRenameBindData.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [elimBound_2, Fin.append_left]
  · funext j
    exact elimBoundIdentity_24 π₁ π₂ μ hμ m y.2 j

theorem elimBoundEqArg_2 (m : ℕ) (y : X N ℓ) :
    elimBound_16 π₁ π₂ μ hμ ((elimBound_2 π₁ π₂ μ hμ).arg m y) = π₂.arg m y := by
  simp only [elimBound_16, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, IdealIndRenameBindData.arg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    simp [elimBound_2, Fin.append_left, Fin.append_right]
  · funext j
    exact elimBoundIdentity_25 π₁ π₂ μ hμ m y.2 j

theorem elimBoundIdentity_26 (m : ℕ) (y : X N ℓ) :
    elimBound_11 π₁ π₂ μ hμ ((elimBound_2 π₁ π₂ μ hμ).arg m y) = μ m := by
  simp only [elimBound_11, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, IdealIndRenameBindData.arg]
  simp [elimBound_2, Fin.append_right]

theorem analyticAtGt_48 {Φ : π₁.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (elimBound_2 π₁ π₂ μ hμ).W N →L[ℂ] π₁.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

theorem analyticAtGt_54 {Φ : π₂.W N → ℂ} (hΦ : AnalyticAt ℂ Φ 0) (L : (elimBound_2 π₁ π₂ μ hμ).W N →L[ℂ] π₂.W N) :
    AnalyticAt ℂ (fun w => Φ (L w)) 0 :=
  AnalyticAt.comp (g := Φ) (f := L) (by rw [map_zero]; exact hΦ) (L.analyticAt 0)

end join

theorem valuationBoundAnalyticAtConst : UnlikelyIntersections.F.TendstoFilterCondition_7 := by
  intro N ℓ T hT S
  refine ⟨⟨valuationBound_7 ℓ, fun _ => 1, valuationBound_81 T hT S, analyticAt_const, fun _ => 1, fun _ => one_ne_zero,
    ?_⟩, fun i => ⟨valuationBound_7 ℓ, linearMapToContinuousLinearMap (valuationBound_7 ℓ) N i, valuationBound_81 T hT S, (linearMapToContinuousLinearMap (valuationBound_7 ℓ) N i).analyticAt 0,
    fun _ => 1, fun _ => one_ne_zero, ?_⟩⟩
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by simp
  · exact Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by
      simp [linearMapToContinuousLinearMap, IdealIndRenameBindData.arg]

theorem analyticAtConstOneNeZero : UnlikelyIntersections.F.TendstoFilterCondition_6 := by
  intro N ℓ T _ S a f ⟨π, Φ, hA, hΦ, γ, hγ, hdiscInProof_2⟩
  by_cases h0 : ∀ᶠ m in filterInProof_5, a m = 0
  · refine ⟨π, fun _ => 0, hA, analyticAt_const, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    filter_upwards [h0] with m hm x _
    exact Eventually.of_forall fun y => by simp [hm]
  · have hNeInProof : ∀ᶠ m in filterInProof_5, a m ≠ 0 := (Filter.hyperfilter ℕ).eventually_not.2 h0
    refine ⟨π, Φ, hA, hΦ, fun m => if a m = 0 then 1 else a m * γ m, fun m => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact one_ne_zero
      · exact mul_ne_zero h (hγ m)
    · filter_upwards [hNeInProof, hdiscInProof_2] with m ham hm x hx
      refine (hm x hx).mono fun y hy => ?_
      simp only [if_neg ham] at hy ⊢
      rw [hy, mul_assoc]

theorem tendstoTendstoConstNhds : UnlikelyIntersections.F.TendstoFilterCondition_4 := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, hSymplecticGroupMembership, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, hMatrixBound_11, hg⟩
  have hμ : Tendsto (fun _ : ℕ => (0 : ℂ)) filterInProof_5 (𝓝 0) := tendsto_const_nhds
  refine ⟨elimBound_2 π₁ π₂ _ hμ, fun w => Φ₁ (elimBound_13 π₁ π₂ _ hμ w) * Φ₂ (elimBound_16 π₁ π₂ _ hμ w),
    elimBound_19 π₁ π₂ _ hμ T S hA₁ hA₂,
    (analyticAtGt_48 π₁ π₂ _ hμ hΦ₁ _).mul (analyticAtGt_54 π₁ π₂ _ hμ hΦ₂ _),
    fun m => γ₁ m * γ₂ m, fun m => mul_ne_zero (hSymplecticGroupMembership m) (hMatrixBound_11 m), ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [elimBoundEqArg, elimBoundEqArg_2] at h1 h2 ⊢
  rw [h1, h2]
  ring

theorem addGt_115 {N ℓ : ℕ} (T : ℕ → ℝ) (S : SequenceOfBlowups_2 N ℓ) (f g : ℕ → X N ℓ → ℂ)
    (π₁ : IdealIndRenameBindData ℓ) (Φ₁ : π₁.W N → ℂ) (γ₁ : ℕ → ℂ) (π₂ : IdealIndRenameBindData ℓ) (Φ₂ : π₂.W N → ℂ) (γ₂ : ℕ → ℂ)
    (hA₁ : IntegralIdentityLogCondition T π₁ S) (hA₂ : IntegralIdentityLogCondition T π₂ S) (hΦ₁ : AnalyticAt ℂ Φ₁ 0) (hΦ₂ : AnalyticAt ℂ Φ₂ 0)
    (hSymplecticGroupMembership : ∀ m, γ₁ m ≠ 0)
    (hf : subringInProof_3 S (fun m x => f m =ᶠ[𝓝 x] fun y => γ₁ m * Φ₁ (π₁.arg m y)))
    (hg : subringInProof_3 S (fun m x => g m =ᶠ[𝓝 x] fun y => γ₂ m * Φ₂ (π₂.arg m y)))
    (hle : ∀ᶠ m in filterInProof_5, ‖γ₂ m / γ₁ m‖ ≤ 1) :
    ArgCondition_3 T S (fun m x => f m x + g m x) := by
  obtain ⟨st, hst⟩ := existsLimSig _ hle
  have hμ : Tendsto (fun m => γ₂ m / γ₁ m - st) filterInProof_5 (𝓝 0) := by
    simpa using hst.sub_const st
  refine ⟨elimBound_2 π₁ π₂ _ hμ, fun w => Φ₁ (elimBound_13 π₁ π₂ _ hμ w) +
      (st + elimBound_11 π₁ π₂ _ hμ w) * Φ₂ (elimBound_16 π₁ π₂ _ hμ w),
    elimBound_19 π₁ π₂ _ hμ T S hA₁ hA₂,
    (analyticAtGt_48 π₁ π₂ _ hμ hΦ₁ _).add ((analyticAt_const.add ((elimBound_11 π₁ π₂ _ hμ).analyticAt 0)).mul
      (analyticAtGt_54 π₁ π₂ _ hμ hΦ₂ _)),
    γ₁, hSymplecticGroupMembership, ?_⟩
  filter_upwards [hf, hg] with m hfm hgm x hx
  filter_upwards [hfm x hx, hgm x hx] with y h1 h2
  simp only [elimBoundEqArg, elimBoundEqArg_2, elimBoundIdentity_26] at h1 h2 ⊢
  rw [h1, h2]
  have e : γ₁ m * (γ₂ m / γ₁ m) = γ₂ m := by field_simp [hSymplecticGroupMembership m]
  linear_combination (-Φ₂ (π₂.arg m y)) * e

theorem addGtFilter : UnlikelyIntersections.F.TendstoFilterCondition_3 := by
  intro N ℓ T _ S f g ⟨π₁, Φ₁, hA₁, hΦ₁, γ₁, hSymplecticGroupMembership, hf⟩ ⟨π₂, Φ₂, hA₂, hΦ₂, γ₂, hMatrixBound_11, hg⟩
  by_cases hle : ∀ᶠ m in filterInProof_5, ‖γ₂ m / γ₁ m‖ ≤ 1
  · exact addGt_115 T S f g π₁ Φ₁ γ₁ π₂ Φ₂ γ₂ hA₁ hA₂ hΦ₁ hΦ₂ hSymplecticGroupMembership hf hg hle
  · have hgt : ∀ᶠ m in filterInProof_5, ¬ ‖γ₂ m / γ₁ m‖ ≤ 1 := (Filter.hyperfilter ℕ).eventually_not.2 hle
    have hle' : ∀ᶠ m in filterInProof_5, ‖γ₁ m / γ₂ m‖ ≤ 1 := by
      filter_upwards [hgt] with m hm
      rw [not_le] at hm
      rw [← inv_div, norm_inv]
      exact inv_le_one_of_one_le₀ hm.le
    have e : (fun m x => f m x + g m x) = fun m x => g m x + f m x := by
      funext m x
      ring
    rw [e]
    exact addGt_115 T S g f π₂ Φ₂ γ₂ π₁ Φ₁ γ₁ hA₂ hA₁ hΦ₂ hΦ₁ hMatrixBound_11 hg hf hle'

def ddImpl {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (v₂ : Fin ℓ → ℂ) (j : Fin π.p) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * ∑ i, ((π.κ j i : ℚ) : ℂ) * v₂ i

def linearMapToContinuousLinearMap_3 {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (N : ℕ) (v₂ : Fin ℓ → ℂ) : π.W N →L[ℂ] π.W N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (0, fun j => w.2.1 j * ddImpl π v₂ j, 0)
      map_add' := fun a b => by ext <;> simp [add_mul]
      map_smul' := fun c w => by ext <;> simp [mul_assoc] }

theorem expGt_36 {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π.p) :
    HasFDerivAt (fun E : Fin ℓ → ℂ => π.c m j * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ∑ i, ((π.κ j i : ℚ) : ℂ) * E i))
      (π.c m j • (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ∑ i, ((π.κ j i : ℚ) : ℂ) * E i) •
        ((2 * (Real.pi : ℂ) * Complex.I) • ∑ i, ((π.κ j i : ℚ) : ℂ) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i))) E := by
  have h1 : HasFDerivAt (fun E : Fin ℓ → ℂ => ∑ i, ((π.κ j i : ℚ) : ℂ) * E i)
      (∑ i, ((π.κ j i : ℚ) : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ℓ => ℂ) i) E :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply (𝕜 := ℂ) i E).const_mul ((π.κ j i : ℚ) : ℂ)
  exact ((h1.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp).const_mul (π.c m j)

theorem hasFDerivAtEqMul {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) (y v : X N ℓ) :
    ∃ L : X N ℓ →L[ℂ] π.W N, HasFDerivAt (π.arg m) L y ∧
      L v = (0, fun j => π.isUnitIffEval m y.2 j * ddImpl π v.2 j, v.1) := by
  have hnuImpl := hasFDerivAt_pi.2 (expGt_36 π m y.2)
  have hIsUnitEqMapNonunit : HasFDerivAt (π.isUnitIffEval m) _ y.2 :=
    hnuImpl.congr_of_eventuallyEq (Eventually.of_forall fun E => by funext j; rfl)
  have hL := (hasFDerivAt_const (π.lam m) y).prodMk
    ((hIsUnitEqMapNonunit.comp y hasFDerivAt_snd).prodMk hasFDerivAt_fst)
  have hL' : HasFDerivAt (π.arg m) _ y :=
    hL.congr_of_eventuallyEq (Eventually.of_forall fun z => rfl)
  refine ⟨_, hL', ?_⟩
  refine Prod.ext (by simp) (Prod.ext (funext fun j => ?_) (by simp))
  simp [IdealIndRenameBindData.isUnitIffEval, eeImpl, ddImpl]
  ring

theorem continuousArg {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) :=
  continuous_iff_continuousAt.2 fun y => by
    obtain ⟨L, hL, -⟩ := hasFDerivAtEqMul π m y 0
    exact hL.continuousAt

theorem subringGtArg {N ℓ : ℕ} (T : ℕ → ℝ) (hT : Tendsto T filterInProof_5 atTop) (S : SequenceOfBlowups_2 N ℓ) (π : IdealIndRenameBindData ℓ)
    (hB : Base T S) (hA : IntegralIdentityLogCondition T π S) (ε : ℝ) (hε : 0 < ε) :
    subringInProof_3 S (fun m x => ‖π.arg m x‖ < ε) := by
  obtain ⟨η, hη, hB⟩ := hB
  have h1 : ∀ᶠ m in filterInProof_5, T m ^ (-η) < ε :=
    ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)
  have h2 : ∀ᶠ m in filterInProof_5, T m ^ (-(1 : ℝ)) < ε :=
    ((tendsto_rpow_neg_atTop one_pos).comp hT).eventually (gt_mem_nhds hε)
  have h3 : ∀ᶠ m in filterInProof_5, ‖π.lam m‖ < ε := by
    have := (Metric.tendsto_nhds.1 π.tendstoGtLam_3) ε hε
    simpa [dist_zero_right] using this
  filter_upwards [h1, h2, h3, hB, hA 1] with m a b c d e x hx
  simp only [IdealIndRenameBindData.arg, Prod.norm_mk]
  exact max_lt c (max_lt (lt_of_le_of_lt (e x hx) b) (lt_of_le_of_lt (d x hx) a))

theorem argEqMul {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) (y v : X N ℓ) :
    ((0, 0, v.1) : π.W N) + linearMapToContinuousLinearMap_3 π N v.2 (π.arg m y) =
      (0, fun j => π.isUnitIffEval m y.2 j * ddImpl π v.2 j, v.1) := by
  ext <;> simp [linearMapToContinuousLinearMap_3, IdealIndRenameBindData.arg]

theorem analyticAtGtFderiv_4 {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (Φ : π.W N → ℂ) (hΦ : AnalyticAt ℂ Φ 0) (v : X N ℓ) :
    AnalyticAt ℂ (fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + linearMapToContinuousLinearMap_3 π N v.2 w)) 0 :=
  (ContinuousLinearMap.analyticAt_bilinear (ContinuousLinearMap.id ℂ (π.W N →L[ℂ] ℂ)) _).comp
    (hΦ.fderiv.prod (analyticAt_const.add ((linearMapToContinuousLinearMap_3 π N v.2).analyticAt 0)))

theorem hballMetric_3 : UnlikelyIntersections.F.TendstoFilterCondition_18 := by
  intro N ℓ T hT S f hB ⟨π, Φ, hA, hΦ, γ, hγ, hdiscInProof_2⟩ v
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_analyticAt ℂ Φ) 0 hΦ
  refine ⟨π, fun w => fderiv ℂ Φ w (((0, 0, v.1) : π.W N) + linearMapToContinuousLinearMap_3 π N v.2 w), hA,
    analyticAtGtFderiv_4 π Φ hΦ v, γ, hγ, ?_⟩
  filter_upwards [hdiscInProof_2, subringGtArg T hT S π hB hA ε hε] with m hm hs x hx
  have hxV : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ Φ (π.arg m y) :=
    (continuousArg π m).continuousAt.preimage_mem_nhds
      ((isOpen_analyticAt ℂ Φ).mem_nhds (hball (by simpa using hs x hx)))
  filter_upwards [(hm x hx).fderiv (𝕜 := ℂ), hxV] with y h1 h2
  obtain ⟨L, hL, basisInProof_18⟩ := hasFDerivAtEqMul π m y v
  have hg : HasFDerivAt (fun y => γ m * Φ (π.arg m y))
      (γ m • (fderiv ℂ Φ (π.arg m y)).comp L) y :=
    (h2.differentiableAt.hasFDerivAt.comp y hL).const_mul (γ m)
  rw [h1, hg.fderiv, argEqMul, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    basisInProof_18, smul_eq_mul]

end

end UnlikelyIntersections.F.IsOpenAnalyticAtNormMkTheory
