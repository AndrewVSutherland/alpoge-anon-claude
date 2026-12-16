import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem normLtR_2 {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    ‖(r : ℂ) * t‖ < r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have : ‖t‖ < 1 := by simpa using ht
  nlinarith [norm_nonneg t]

private theorem mulMemMetric {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  exact (normLtR_2 hr ht).trans_le hr1

private theorem mulGt_86 {κ : Type} {f : ℂ → κ → ℂ} (hf : OpensDifferentiableAtToMulData f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    OpensDifferentiableAtToMulData fun t => f ((r : ℂ) * t) := by
  intro i
  exact (hf i).comp ((differentiable_id.const_mul (r : ℂ)).differentiableOn)
    (fun t ht => mulMemMetric hr hr1 ht)

private theorem mulGt_78 {κ : Type} {n : ℕ} {f : ℂ → κ → ℂ} (hf : MvPolynomialMetricCondition n f) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : MvPolynomialMetricCondition n fun t => f ((r : ℂ) * t) := by
  intro j
  obtain ⟨P, hP, h⟩ := hf j
  exact ⟨P, hP, fun t ht => h _ (mulMemMetric hr hr1 ht)⟩

private theorem mulGt_104 {τ : ℂ → Pt g} (hτ : MetricBallCondition τ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    MetricBallCondition fun t => τ ((r : ℂ) * t) := by
  obtain ⟨t2SpaceInProof_4, hs, t₁, ht₁, hNeInProof⟩ := hτ
  refine ⟨mulGt_86 (f := existsNeZeroInjective τ) t2SpaceInProof_4 hr hr1, fun t ht => hs _ (mulMemMetric hr hr1 ht), ?_⟩
  by_contra hc
  push Not at hc
  apply hNeInProof
  ext a b
  have han : AnalyticOnNhd ℂ (fun t => τ t a b) (Metric.ball 0 1) :=
    (t2SpaceInProof_4 (a, b)).analyticOnNhd Metric.isOpen_ball
  have logHeightLeFinrank : (fun t => τ t a b) =ᶠ[nhds 0] fun _ => τ 0 a b := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
    have hmem : (r : ℂ)⁻¹ * t ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [mem_ball_zero_iff] at ht
      rw [inv_mul_lt_iff₀ hr, mul_one]
      exact ht
    have := hc _ hmem
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul, mul_zero] at this
    rw [this]
  exact han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos) logHeightLeFinrank ht₁

private theorem differentiableOnGtSpanBound {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → Pt g} (hτ : OpensDifferentiableAtToMulData (existsNeZeroInjective τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ pNeEval g) (i : toLexInProof g M) :
    DifferentiableOn ℂ (fun t => spanBound M (τ t) i) (Metric.ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun t => (fun a b => τ t a b : Fin g → Fin g → ℂ)) (Metric.ball 0 1) :=
    differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => hτ (a, b)
  exact (hb.differentiableAtGtTop i).comp h1 (fun t ht => hs t ht)

private theorem differentiableOnGtMetric {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → Pt g} (hτ : OpensDifferentiableAtToMulData (existsNeZeroInjective τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ pNeEval g) {f : Pt g → ℂ} (hf : f ∈ F.isHomogeneousIdentity (spanBound M)) :
    DifferentiableOn ℂ (fun t => f (τ t)) (Metric.ball 0 1) := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  have hφ := differentiableOnGtSpanBound hb hτ hs
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (hφ i)

private theorem metricEqZero_4 {f₁ f₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1)) (h₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t * f₂ t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, f₂ t = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t₁, ht₁, hf₁⟩, t₂, ht₂, hf₂⟩ := hc
  have ha₁ := h₁.analyticOnNhd Metric.isOpen_ball
  have ha₂ := h₂.analyticOnNhd Metric.isOpen_ball
  have logHeightLeFinrank : f₂ =ᶠ[nhds t₁] 0 := by
    filter_upwards [(ha₁ t₁ ht₁).continuousAt.eventually_ne hf₁, Metric.isOpen_ball.mem_nhds ht₁]
      with t ht ht'
    exact (mul_eq_zero.1 (h t ht')).resolve_left ht
  exact hf₂ (ha₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    ht₁ logHeightLeFinrank ht₂)

private theorem countableInProof_28 (Γ : Subgroup (submoduleAddSubmonoid g)) (p : Pt g) : (fixedFieldMemIcc Γ {p}).Countable := by
  have : Countable (matrixSymplecticGroup g ℤ) := inferInstanceAs (Countable (idealMvPowerSeries_2 g → idealMvPowerSeries_2 g → ℤ))
  refine (Set.countable_range fun γ : submoduleAddSubmonoid g => arithmeticActionImpl γ.1 p).mono ?_
  rintro _ ⟨γ, -, _, rfl, rfl⟩
  exact ⟨γ, rfl⟩

private theorem notMetricBall {τ : ℂ → Pt g} (hτ : MetricBallCondition τ) :
    ¬ (τ '' Metric.ball 0 1).Countable := by
  obtain ⟨t2SpaceInProof_4, -, t₁, ht₁, hNeInProof⟩ := hτ
  obtain ⟨a, b, hab⟩ : ∃ a b, τ t₁ a b ≠ τ 0 a b := by
    by_contra h
    push Not at h
    exact hNeInProof (Matrix.ext h)
  intro hcountImpl
  set φ : ℂ → ℝ := fun t => ‖τ t a b - τ 0 a b‖ with hφ
  have hcont : ContinuousOn φ (Metric.ball 0 1) :=
    (((t2SpaceInProof_4 (a, b)).continuousOn).sub continuousOn_const).norm
  have hconn : IsPreconnected (φ '' Metric.ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ hcont
  have hc' : (φ '' Metric.ball 0 1).Countable := by
    have : φ '' Metric.ball 0 1 = (fun x : Pt g => ‖x a b - τ 0 a b‖) '' (τ '' Metric.ball 0 1) := by
      rw [Set.image_image]
    rw [this]
    exact hcountImpl.image _
  have hpos : 0 < φ t₁ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hIccEqIco : Set.Icc 0 (φ t₁) ⊆ φ '' Metric.ball 0 1 :=
    hconn.Icc_subset ⟨0, Metric.mem_ball_self one_pos, by simp [hφ]⟩ ⟨t₁, ht₁, rfl⟩
  have h0 := MeasureTheory.measure_mono_null hIccEqIco (hc'.measure_zero MeasureTheory.volume)
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
  linarith

private theorem spanBound_28 {M : ℕ} {Y Z : Set (Pt g)} (hZImpl : F.ClosedImpl (pNeEval g) (F.isHomogeneousIdentity (spanBound M)) Z)
    (algebraMapInProof_154 : Y ⊆ Z) :
    {x ∈ pNeEval g | ∀ f ∈ F.isHomogeneousIdentity (spanBound M), (∀ y ∈ Y, f y = 0) → f x = 0} ⊆ Z := by
  obtain ⟨T, hT, rfl⟩ := hZImpl
  intro x hx
  exact ⟨hx.1, fun f hf => hx.2 f (hT hf) fun y hy => (algebraMapInProof_154 hy).2 f hf⟩

end SiegelModularVarieties

theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.submoduleMatrix_87 : SiegelModularVarieties.TendstoFilterCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition_3 → SiegelModularVarieties.submoduleMatrix_4 → SiegelModularVarieties.CharZeroCardCondition → SiegelModularVarieties.LieSubmoduleSubmoduleCondition_6 → SiegelModularVarieties.F.submoduleMatrix_9 → SiegelModularVarieties.F.ModelClosedConditionCondition_2 → SiegelModularVarieties.F.ModelClosedConditionCondition → SiegelModularVarieties.F.submoduleMatrix → SiegelModularVarieties.LieArithmeticActionCondition → SiegelModularVarieties.LieCastCondition → SiegelModularVarieties.T2Impl := by
  intro hL2 _ frameInProof_16 hA2 conjInProof_5 hLie hK1 hK2 hMulDistinct_2 hN1 hCls coefficientNormInProof g M 𝒯 hMulPosIdentity_9 hASImpl V 𝔥 N v τ w hV lmulCharpoly_4 hw hw1 hw0
    hproj hadm hmdImpl hτ
  have hMetricIdentity_11 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hps : τ 0 ∈ SiegelModularVarieties.pNeEval g := lmulCharpoly_4.2.1 0 hMetricIdentity_11
  obtain ⟨c, c', η, -, -, -, -, -, hbase⟩ := hMulPosIdentity_9.2.2
  have hA := hA2 g M 𝒯 hMulPosIdentity_9
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (hA.2.2.2.1 (τ 0) hps)
  have hcont : ContinuousAt (fun t => SiegelModularVarieties.spanBound M (τ t) c₀) 0 :=
    ((SiegelModularVarieties.differentiableOnGtSpanBound hbase lmulCharpoly_4.1 lmulCharpoly_4.2.1 c₀).differentiableAt
      (Metric.isOpen_ball.mem_nhds hMetricIdentity_11)).continuousAt
  obtain ⟨ε, hε, hLeftNeZeroOfMulDistinct⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_ne hc₀)
  set r : ℝ := min ε 1 with aevalCoeff_6
  have hr : 0 < r := lt_min hε one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  set τ₁ : ℂ → SiegelModularVarieties.Pt g := fun t => τ ((r : ℂ) * t) with hτ₁
  set w₁ : ℂ → SiegelModularVarieties.DerivationConstLinOrdCases g ℂ := fun t => w ((r : ℂ) * t) with hw₁
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 :=
    fun t ht => SiegelModularVarieties.mulMemMetric hr hr1 ht
  have h0 : τ₁ 0 = τ 0 := by simp [hτ₁]
  have hMulGtIdentity : SiegelModularVarieties.MetricBallCondition τ₁ := SiegelModularVarieties.mulGt_104 lmulCharpoly_4 hr hr1
  have hValueNeZero_31 : ∀ t ∈ Metric.ball (0 : ℂ) 1, SiegelModularVarieties.spanBound M (τ₁ t) c₀ ≠ 0 := by
    intro t ht
    refine hLeftNeZeroOfMulDistinct ?_
    rw [dist_zero_right]
    exact (SiegelModularVarieties.normLtR_2 hr ht).trans_le (min_le_left _ _)
  obtain ⟨𝔩, hNormalIdentity, hws, hPowEqHcast⟩ := hASImpl τ₁ c₀ hMulGtIdentity hValueNeZero_31
  rw [h0] at hNormalIdentity hws hPowEqHcast
  have hCoefficientNormIdentity_8 := coefficientNormInProof g 𝔥 𝔩 N v τ₁ w₁ hMulGtIdentity.1 (SiegelModularVarieties.mulGt_86 hw hr hr1) (SiegelModularVarieties.mulGt_78 hw1 hr hr1)
    (by simpa [hw₁] using hw0) hproj (by rwa [h0]) (by rwa [h0])
    (fun t ht => by rw [h0]; exact ⟨hws t ht, (hτ _ (hmem t ht)).2⟩)
  rw [h0] at hCoefficientNormIdentity_8
  set Y : Set (SiegelModularVarieties.Pt g) := τ₁ '' Metric.ball 0 1 with hY
  set W : Set (SiegelModularVarieties.Pt g) :=
    {x ∈ SiegelModularVarieties.pNeEval g | ∀ f ∈ SiegelModularVarieties.F.isHomogeneousIdentity (SiegelModularVarieties.spanBound M), (∀ y ∈ Y, f y = 0) → f x = 0} with hW
  have hmodImpl := conjInProof_5 g M 𝒯 hMulPosIdentity_9
  have hYX : Y ⊆ SiegelModularVarieties.pNeEval g := by
    rintro _ ⟨t, ht, rfl⟩
    exact hMulGtIdentity.2.1 t ht
  have hYW : Y ⊆ W := fun y hy => ⟨hYX hy, fun f _ hf => hf y hy⟩
  have hBall_9 : τ 0 ∈ Y := ⟨0, hMetricIdentity_11, h0⟩
  have hpW : τ 0 ∈ W := hYW hBall_9
  have hWsubImpl : SiegelModularVarieties.F.Subvariety (SiegelModularVarieties.pNeEval g) (SiegelModularVarieties.F.isHomogeneousIdentity (SiegelModularVarieties.spanBound M)) W := by
    refine (hK2 _ _ _ _ _ hmodImpl).1 Y hYX ⟨_, hBall_9⟩ ?_
    intro f hf f' hf' hff'
    have hd := SiegelModularVarieties.differentiableOnGtMetric hbase hMulGtIdentity.1 hMulGtIdentity.2.1 hf
    have hd' := SiegelModularVarieties.differentiableOnGtMetric hbase hMulGtIdentity.1 hMulGtIdentity.2.1 hf'
    rcases SiegelModularVarieties.metricEqZero_4 hd hd' (fun t ht => hff' _ ⟨t, ht, rfl⟩) with h | h
    · left
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
    · right
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
  have hWV : W ⊆ V := SiegelModularVarieties.spanBound_28 hV (by
    rintro _ ⟨t, ht, rfl⟩
    exact (hτ _ (hmem t ht)).1)
  obtain ⟨hnoeth, hDimIdentity_4⟩ := hMulDistinct_2 _ _ _ _ _ hmodImpl
  have hprime := ((hK2 _ _ _ _ _ hmodImpl).2 c₀).1 W hWsubImpl ⟨_, hpW, hc₀⟩
  have hHWsubIdentity := hDimIdentity_4 W c₀ hWsubImpl ⟨_, hpW, hc₀⟩
  set a := SiegelModularVarieties.F.dim (SiegelModularVarieties.pNeEval g) (SiegelModularVarieties.F.isHomogeneousIdentity (SiegelModularVarieties.spanBound M)) W with ha
  have logHeightLeNum : SiegelModularVarieties.MvPolynomialMetricCondition a fun t => SiegelModularVarieties.matrixIdentity_3 M c₀ (τ₁ t) := by
    intro j
    have hnot : ¬ SiegelModularVarieties.F.MvPolynomialRenameCondition (SiegelModularVarieties.F.existsDifferentiableOnMetric (SiegelModularVarieties.spanBound M) c₀ W) j := by
      intro hind
      have := ((hK1 _ _ hprime.1).1 (a + 1)).2 ⟨j, hind⟩
      omega
    simp only [SiegelModularVarieties.F.MvPolynomialRenameCondition, not_forall] at hnot
    obtain ⟨R, hNsmulMemIdentity, hR⟩ := hnot
    refine ⟨R, hR, fun t ht => ?_⟩
    have hx : SiegelModularVarieties.F.totalDegreeEqAeval (SiegelModularVarieties.spanBound M) c₀ (τ₁ t) ∈
        SiegelModularVarieties.F.totalDegreeEqAeval (SiegelModularVarieties.spanBound M) c₀ '' {x ∈ W | SiegelModularVarieties.spanBound M x c₀ ≠ 0} :=
      ⟨τ₁ t, ⟨hYW ⟨t, ht, rfl⟩, hValueNeZero_31 t ht⟩, rfl⟩
    have := (MvPolynomial.mem_vanishingIdeal_iff.1 hNsmulMemIdentity) _ hx
    simpa [MvPolynomial.aeval_rename, SiegelModularVarieties.F.totalDegreeEqAeval, SiegelModularVarieties.matrixIdentity_3, Function.comp_def] using this
  have hBall_7 := hPowEqHcast _ a hCoefficientNormIdentity_8 logHeightLeNum
  obtain ⟨hFrame_76, hadm₂, hTotalDegreeEqBy_3, -, hFrame_111⟩ := (frameInProof_16 g (τ 0)).2.2.1 𝔩 hNormalIdentity
  have sliceInProof_18 := ((frameInProof_16 g (τ 0)).2.1 𝔥 hadm).2.2.2.2.2 hmdImpl.le
  rw [← sliceInProof_18] at hFrame_111
  have hle : SiegelModularVarieties.minpolyIdentity hFrame_76 (τ 0) ≤ SiegelModularVarieties.sd (τ 0) + a := by omega
  obtain ⟨hFrame_102, hFrame_98, -⟩ := (frameInProof_16 g (τ 0)).2.1 hFrame_76 hadm₂
  obtain ⟨hS₂, hBall_25⟩ := (hLie g M 𝒯 hMulPosIdentity_9).1 hFrame_76 (τ 0) hFrame_102
  have hArithmeticActionIdentity_4 : ∀ x : SiegelModularVarieties.Pt g, SiegelModularVarieties.arithmeticActionImpl (1 : SiegelModularVarieties.submoduleAddSubmonoid g).1 x = x := by
    intro x
    rw [(hL2 g).1]
    simpa [SiegelModularVarieties.derivationInProof] using ((hL2 g).2.2.1 x).1
  have hSpanBoundIdentity_2 : W ⊆ SiegelModularVarieties.fixedFieldMemIcc (SiegelModularVarieties.adjoinLeSubmodule g M) (SiegelModularVarieties.submoduleSubmodule hFrame_76 (τ 0)) := SiegelModularVarieties.spanBound_28 hS₂.1 (by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨1, (SiegelModularVarieties.adjoinLeSubmodule g M).one_mem, τ₁ t, ?_, (hArithmeticActionIdentity_4 _).symm⟩
    rw [← hFrame_98]
    exact hTotalDegreeEqBy_3 (hws t ht))
  have hSubmoduleSubmoduleIdentity_3 : SiegelModularVarieties.ArithmeticActionCondition (SiegelModularVarieties.adjoinLeSubmodule g M) (SiegelModularVarieties.fixedFieldMemIcc (SiegelModularVarieties.adjoinLeSubmodule g M) (SiegelModularVarieties.submoduleSubmodule hFrame_76 (τ 0))) :=
    ((hCls g M 𝒯 hMulPosIdentity_9).1 _).2 ⟨hFrame_76, τ 0, hadm₂, rfl⟩
  have hmono := (hN1 _ _ _ hnoeth).2.2.2.1
  obtain ⟨hFrame_94, hFrame_87, -⟩ := (frameInProof_16 g (τ 0)).2.2.2 hps
  obtain ⟨hO, -⟩ := (hLie g M 𝒯 hMulPosIdentity_9).1 ⊥ (τ 0) hFrame_94
  rw [hFrame_87] at hO
  have hOW : SiegelModularVarieties.fixedFieldMemIcc (SiegelModularVarieties.adjoinLeSubmodule g M) {τ 0} ⊆ W := by
    rintro x ⟨γ, hγ, y, rfl, rfl⟩
    rw [← hA.2.2.2.2.2.1 W hWsubImpl.1]
    exact ⟨γ, hγ, τ 0, hpW, rfl⟩
  have hOne : SiegelModularVarieties.fixedFieldMemIcc (SiegelModularVarieties.adjoinLeSubmodule g M) {τ 0} ≠ W := by
    intro hOW'
    exact SiegelModularVarieties.notMetricBall hMulGtIdentity
      (((SiegelModularVarieties.countableInProof_28 _ _).mono (hOW' ▸ hYW)))
  have hdim1 : 1 ≤ a := by
    have := ((hN1 _ _ _ hnoeth).2.2.2.2 _ hO).2 W hWsubImpl (ssubset_of_subset_of_ne hOW hOne)
    omega
  refine ⟨W, hWsubImpl, hpW, hWV, hdim1, fun x hx => ?_⟩
  obtain ⟨hIsLeastSubsetS, -, -⟩ := (hCls g M 𝒯 hMulPosIdentity_9).2.2 x hx.1
  obtain ⟨-, hBall_24, -⟩ := (hCls g M 𝒯 hMulPosIdentity_9).2.2 (τ 0) hps
  have h1 := hmono _ _ (hIsLeastSubsetS.2 ⟨hSubmoduleSubmoduleIdentity_3, hSpanBoundIdentity_2 hx⟩)
  have h2 : SiegelModularVarieties.F.dim (SiegelModularVarieties.pNeEval g) (SiegelModularVarieties.F.isHomogeneousIdentity (SiegelModularVarieties.spanBound M)) (SiegelModularVarieties.lieMvPolynomial M (τ 0)) = SiegelModularVarieties.sd (τ 0) := hBall_24
  have h3 : SiegelModularVarieties.F.dim (SiegelModularVarieties.pNeEval g) (SiegelModularVarieties.F.isHomogeneousIdentity (SiegelModularVarieties.spanBound M)) (SiegelModularVarieties.fixedFieldMemIcc (SiegelModularVarieties.adjoinLeSubmodule g M) (SiegelModularVarieties.submoduleSubmodule hFrame_76 (τ 0))) =
      SiegelModularVarieties.minpolyIdentity hFrame_76 (τ 0) := hBall_25
  omega
