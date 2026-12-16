import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log

private def logExp_6 (w s : ℝ) : ℝ := w * Real.log (1 + Real.exp (s / w))

private def expInProof_93 (w s : ℝ) : ℝ := Real.exp (s / w) / (1 + Real.exp (s / w))

private lemma contDiffLogExp (w : ℝ) : ContDiff ℝ ∞ (logExp_6 w) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_id.div_const w).exp).log fun s => by positivity)

private lemma hasDerivAtGtExp_4 (w s : ℝ) :
    HasDerivAt (fun s => Real.exp (s / w)) (Real.exp (s / w) * (1 / w)) s :=
  ((hasDerivAt_id s).div_const w).exp

private lemma derivEqExp {w : ℝ} (hw : w ≠ 0) : deriv (logExp_6 w) = expInProof_93 w := by
  funext s
  have h := (((hasDerivAtGtExp_4 w s).const_add 1).log (by positivity)).const_mul w
  rw [show logExp_6 w = fun s => w * Real.log (1 + Real.exp (s / w)) from rfl, h.deriv, expInProof_93]
  field_simp

private lemma derivEqExp_2 {w : ℝ} (hw : w ≠ 0) (s : ℝ) :
    deriv (expInProof_93 w) s = expInProof_93 w s * (1 - expInProof_93 w s) / w := by
  have h := (hasDerivAtGtExp_4 w s).div ((hasDerivAtGtExp_4 w s).const_add 1) (by positivity)
  have h' : HasDerivAt (fun s => Real.exp (s / w) / (1 + Real.exp (s / w)))
      ((Real.exp (s / w) * (1 / w) * (1 + Real.exp (s / w)) - Real.exp (s / w) * (Real.exp (s / w) * (1 / w))) /
        (1 + Real.exp (s / w)) ^ 2) s := h
  rw [show expInProof_93 w = fun s => Real.exp (s / w) / (1 + Real.exp (s / w)) from rfl,
    h'.deriv]
  have : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  field_simp

private lemma expPos_16 (w s : ℝ) : 0 < expInProof_93 w s := by
  unfold expInProof_93; positivity

private lemma expLtOne (w s : ℝ) : expInProof_93 w s < 1 := by
  unfold expInProof_93
  rw [div_lt_one (by positivity)]
  linarith

private lemma logExpNonneg_2 {w : ℝ} (hw : 0 ≤ w) (s : ℝ) : 0 ≤ logExp_6 w s :=
  mul_nonneg hw (Real.log_nonneg (by linarith [Real.exp_pos (s / w)]))

private lemma logExpNonpos {w : ℝ} (hw : 0 < w) (s : ℝ) : s - logExp_6 w s ≤ 0 := by
  unfold logExp_6
  have h : s / w ≤ Real.log (1 + Real.exp (s / w)) := by
    have := Real.log_le_log (Real.exp_pos (s / w)) (by linarith : Real.exp (s / w) ≤ 1 + Real.exp (s / w))
    rwa [Real.log_exp] at this
  have := mul_le_mul_of_nonneg_left h hw.le
  rw [mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma logExpLeLog {w s : ℝ} (hw : 0 < w) (h : expInProof_93 w s ≤ 1 / 2) :
    logExp_6 w s ≤ w * Real.log 2 := by
  unfold expInProof_93 at h
  unfold logExp_6
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [div_le_iff₀ hp] at h
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (by linarith)) hw.le

private lemma oneLeExp_7 {w s : ℝ} (h : 1 / 2 ≤ expInProof_93 w s) : 1 ≤ Real.exp (s / w) := by
  unfold expInProof_93 at h
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [le_div_iff₀ hp] at h
  linarith

private lemma sNonneg_2 {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ expInProof_93 w s) : 0 ≤ s := by
  have h1 := oneLeExp_7 h
  have h2 : 0 ≤ s / w := by
    have := Real.log_nonneg h1
    rwa [Real.log_exp] at this
  have := mul_nonneg hw.le h2
  rwa [mul_div_cancel₀ s hw.ne'] at this

private lemma logLeLogExp {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ expInProof_93 w s) :
    -(w * Real.log 2) ≤ s - logExp_6 w s := by
  have h1 := oneLeExp_7 h
  unfold logExp_6
  have h2 : Real.log (1 + Real.exp (s / w)) ≤ Real.log 2 + s / w := by
    have h3 : Real.log (2 * Real.exp (s / w)) = Real.log 2 + s / w := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    rw [← h3]
    exact Real.log_le_log (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left h2 hw.le
  rw [mul_add, mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma logStrictBound_13 {w s ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (h₁ : ε < expInProof_93 w s)
    (h₂ : expInProof_93 w s < 1 - ε) : |s| < w * Real.log (1 / ε) := by
  unfold expInProof_93 at h₁ h₂
  set e := Real.exp (s / w) with he
  have he0 : 0 < e := Real.exp_pos _
  have hp : (0 : ℝ) < 1 + e := by positivity
  rw [lt_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  have hSubMemPow : ε < 1 / 2 := by nlinarith
  have hupImpl : e < 1 / ε := by rw [lt_div_iff₀ hε]; nlinarith
  have hlo : ε < e := by nlinarith
  have hs : s = w * Real.log e := by rw [he, Real.log_exp, mul_div_cancel₀ s hw.ne']
  have hL1Impl : Real.log e < Real.log (1 / ε) := Real.log_lt_log he0 hupImpl
  have hL2 : -Real.log (1 / ε) < Real.log e := by
    rw [one_div, Real.log_inv, neg_neg]; exact Real.log_lt_log hε hlo
  rw [hs, abs_lt]
  constructor <;> nlinarith

private lemma fderivIdentity_43 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f - h)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ h) y := by
  have logHeightLeFinrank : fderiv ℝ (f - h) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz botInProof_2
    exact fderiv_sub (hfz.differentiableAt (by norm_num)) (botInProof_2.differentiableAt (by norm_num))
  rw [logHeightLeFinrank.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma fderivIdentity_42 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f + h)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ h) y := by
  have logHeightLeFinrank : fderiv ℝ (f + h) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz botInProof_2
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (botInProof_2.differentiableAt (by norm_num))
  rw [logHeightLeFinrank.fderiv_eq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma fderivIdentity_7 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    fderivInProof (f - h) y v = fderivInProof f y v - fderivInProof h y v := by
  simp only [fderivInProof, fderivIdentity_43 hf hh]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

private lemma addIdentity_29 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    fderivInProof (f + h) y v = fderivInProof f y v + fderivInProof h y v := by
  simp only [fderivInProof, fderivIdentity_42 hf hh]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma continuousOnGtNorm {N : ℕ} {t : Space N → ℝ} (ht : ContDiffOn ℝ ∞ t {0}ᶜ)
    {v : Space N → Space N} (hvImpl : Continuous v) :
    ContinuousOn (fun y => ‖endInProof_2 (fun z => (t z : ℂ)) y (v y)‖ ^ 2) {0}ᶜ := by
  have hT : ContDiffOn ℝ ∞ (fun z => (t z : ℂ)) {0}ᶜ := ofRealCLM.contDiff.comp_contDiffOn ht
  have hD := hT.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have h1 := hD.clm_apply hvImpl.continuousOn
  have h2 := hD.clm_apply (hvImpl.const_smul I).continuousOn
  simp only [endInProof_2]
  exact ((h1.sub (continuousOn_const.mul h2)).div_const 2).norm.pow 2

private lemma continuousDetIdentity {N : ℕ} : Continuous (detIdentity : Space N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma valueNeZero_260 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E → ℝ} {y : E}
    (ht : DifferentiableAt ℝ t y) {s : Set E} {V : E} (hV : V ∈ Submodule.span ℂ s)
    (hNeInProof : fderiv ℝ t y V ≠ 0) : ∃ v ∈ s, endInProof_2 (fun z => (t z : ℂ)) y v ≠ 0 := by
  set D := fderiv ℝ t y with hD
  have hd : fderiv ℝ (fun z => (t z : ℂ)) y = ofRealCLM.comp D :=
    (ofRealCLM.hasFDerivAt.comp y ht.hasFDerivAt).fderiv
  have hdel : ∀ v, endInProof_2 (fun z => (t z : ℂ)) y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    intro v; simp only [endInProof_2, hd, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  have hsmulImpl : ∀ (c : ℂ) (v : E), c • v = c.re • v + c.im • (I • v) := by
    intro c v
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  let W : Submodule ℂ E :=
    { carrier := {v | D v = 0 ∧ D (I • v) = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, map_add, smul_add, ha.1, hb.1, ha.2, hb.2, add_zero, and_self]
      zero_mem' := by simp
      smul_mem' := fun c v hvImpl => by
        have hIooIdentity : I • I • v = -v := by rw [smul_smul, I_mul_I, neg_one_smul]
        refine ⟨?_, ?_⟩
        · show D (c • v) = 0
          rw [hsmulImpl, map_add, map_smul D c.re v, map_smul D c.im (I • v), hvImpl.1, hvImpl.2]; simp
        · show D (I • c • v) = 0
          rw [show I • c • v = c • I • v from smul_comm I c v, hsmulImpl c (I • v), map_add, map_smul D c.re (I • v),
            map_smul D c.im (I • I • v), hIooIdentity, map_neg, hvImpl.1, hvImpl.2]; simp }
  by_contra h
  push Not at h
  have hsWImpl : s ⊆ W := fun v hvImpl => by
    have h0 := h v hvImpl
    rw [hdel] at h0
    have h1 : (D v : ℂ) - I * (D (I • v) : ℂ) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · norm_num at h
    have hreImpl := congrArg Complex.re h1
    have himImpl := congrArg Complex.im h1
    simp at hreImpl himImpl
    exact ⟨hreImpl, himImpl⟩
  exact hNeInProof (Submodule.span_le.mpr hsWImpl hV).1

private lemma mBound_16 {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {t P : X → ℝ} (ht : ContinuousOn t S) (hP : ContinuousOn P S) (hP0 : ∀ y ∈ S, 0 ≤ P y)
    (hpos : ∀ y ∈ S, t y = 0 → 0 < P y) : ∃ τ > 0, ∃ m > 0, ∀ y ∈ S, |t y| < τ → m ≤ P y := by
  rcases S.eq_empty_or_nonempty with rfl | hNeInProof
  · exact ⟨1, one_pos, 1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨x, hx, hminImpl⟩ := hS.exists_isMinOn hNeInProof (ht.abs.add hP)
  have hx0 : 0 < |t x| + P x := by
    rcases eq_or_ne (t x) 0 with h | h
    · rw [h, abs_zero, zero_add]; exact hpos x hx h
    · have := abs_pos.mpr h; linarith [hP0 x hx]
  refine ⟨(|t x| + P x) / 2, by positivity, (|t x| + P x) / 2, by positivity, fun y hy intermediateFieldAdjoin_54 => ?_⟩
  have := isMinOn_iff.mp hminImpl y hy
  simp only [Pi.add_apply] at this
  linarith [abs_nonneg (t y)]

private lemma cNePts {N n : ℕ} (C : Cone N n)
    (hC : ∀ y ∈ C.pts, ∀ c : ℂ, c ≠ 0 → c • y ∈ C.pts) {y : Space N} (hy : y ∈ C.pts) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y' ∈ {z ∈ C.pts | detIdentity z = 1}, y = c • y' := by
  have hy0 : y ≠ 0 := hy.1
  have hpos : 0 < detIdentity y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩
  set r := Real.sqrt (detIdentity y) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨r, hc, (r : ℂ)⁻¹ • y, ⟨hC y hy _ (inv_ne_zero hc), ?_⟩, (smul_inv_smul₀ hc y).symm⟩
  have hn : ∀ i, ‖((r : ℂ)⁻¹ • y) i‖ ^ 2 = r⁻¹ ^ 2 * ‖y i‖ ^ 2 := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hr0.le, mul_pow]
  simp only [detIdentity, hn, ← Finset.mul_sum]
  change r⁻¹ ^ 2 * detIdentity y = 1
  rw [inv_pow, hr, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma addApply {N : ℕ} {f h : Space N → ℝ} (hf : ContDiffOnCondition f) (hh : ContDiffOnCondition h) :
    ContDiffOnCondition (f + h) :=
  ⟨hf.1.add hh.1, fun c y hc => by simp only [Pi.add_apply, hf.2 c y hc, hh.2 c y hc]⟩

private lemma subApply {N : ℕ} {f h : Space N → ℝ} (hf : ContDiffOnCondition f) (hh : ContDiffOnCondition h) :
    ContDiffOnCondition (f - h) :=
  ⟨hf.1.sub hh.1, fun c y hc => by simp only [Pi.sub_apply, hf.2 c y hc, hh.2 c y hc]⟩

theorem formHeightToCone : PtsConditionCondition_3 := by
  intro formHeightInProof_13 fderivInProof_19 hclosedInProof_3 dualInProof_77 formHeightImpl formHeightInProof_14 N n C δ φ ψ η hn hη hφ hψ hPolynomialDistinct_3
  obtain ⟨hValuationLeOneIffIdentity_4, hAbcAndLogarithmicRadicalBound⟩ := hφ
  have hToConeIdentity := hclosedInProof_3 N n C.toCone
  have hne0 : ∀ y ∈ C.pts, y ≠ 0 := fun y hy => hy.1
  have hopen : IsOpen ({0}ᶜ : Set (Space N)) := isOpen_compl_singleton
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hContDiffAtIdentity_10 : ∀ {f : Space N → ℝ}, ContDiffOnCondition f → ∀ {y : Space N}, y ≠ 0 → ContDiffAt ℝ 2 f y :=
    fun hf y hy => (hf.1.contDiffAt (hopen.mem_nhds hy)).of_le h2
  set S : Set (Space N) := {y ∈ C.pts | detIdentity y = 1} with hSdef
  have hIsCompactIdentity : IsCompact S := hToConeIdentity.1
  have hPtsIdentity_4 : S ⊆ C.pts := fun y hy => hy.1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => hne0 y hy.1
  obtain ⟨ε₁, hε₁, hLinearIndependentSmulIdentity⟩ := (formHeightInProof_14 N n C δ hn).2.2.2 φ hValuationLeOneIffIdentity_4 S hPtsIdentity_4 hIsCompactIdentity (fun y hy => hAbcAndLogarithmicRadicalBound y hy.1)
  have hSelfOfNhdsSetIdentity := hLinearIndependentSmulIdentity.self_of_nhdsSet
  have hdc : ContinuousOn (fun y => ψ y - φ y) S :=
    (hψ.1.continuousOn.mono hS0).sub (hValuationLeOneIffIdentity_4.1.continuousOn.mono hS0)
  set K : Set (Space N) := S ∩ (fun y => ψ y - φ y) ⁻¹' Iic (η / 2) with hLogIdentity_4
  have hIsCompactIdentity_2 : IsCompact K :=
    hIsCompactIdentity.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed hIsCompactIdentity.isClosed isClosed_Iic) inter_subset_left
  have hPtsIdentity : K ⊆ C.pts := fun y hy => hy.1.1
  obtain ⟨ε₂, hε₂, hHdisc⟩ := (formHeightInProof_14 N n C δ hn).2.2.2 ψ hψ K hPtsIdentity hIsCompactIdentity_2 (fun y hy => hPolynomialDistinct_3 y hy.1.1 (by
    have := hy.2
    simp only [mem_preimage, mem_Iic] at this
    linarith))
  have hSelfOfNhdsSetIdentity_2 := hHdisc.self_of_nhdsSet
  set η₁ := min (ε₂ / 2) (η / 4) with minInProof_26
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  have hMinLeLeftIdentity_4 : η₁ ≤ ε₂ / 2 := min_le_left _ _
  have hMinLeRightIdentity_6 : η₁ ≤ η / 4 := min_le_right _ _
  obtain ⟨g, hPlaceIdentity_4, hToConeSubApply_2, hToConeSubApply⟩ := dualInProof_77 N n C.toCone (ψ - φ) (subApply hψ hValuationLeOneIffIdentity_4) η₁ hη₁
  set ψ₁ := ψ + g with contDiffAtInProof_20
  have hAddApplyIdentity : ContDiffOnCondition ψ₁ := addApply hψ hPlaceIdentity_4
  set t := φ - ψ₁ with htdef
  have hAlgOfSizeIdentity : ContDiffOnCondition t := subApply hValuationLeOneIffIdentity_4 hAddApplyIdentity
  have htv : ∀ z, t z = φ z - ψ z - g z := fun z => by
    simp only [htdef, contDiffAtInProof_20, Pi.sub_apply, Pi.add_apply]; ring
  obtain ⟨b₁, hb₁⟩ := (formHeightImpl N n C δ φ hValuationLeOneIffIdentity_4).2.1
  obtain ⟨b₂, hb₂⟩ := (formHeightImpl N n C δ ψ₁ hAddApplyIdentity).2.1
  set B := |b₁| + |b₂| with hBdefImpl
  have hB : 0 ≤ B := by positivity
  have hBallMembership_7 : ∀ y ∈ C.pts, ∀ V, 0 ≤ measurableEqCons y V := fun y hy V => (((fderivInProof_19 N 0).2 y (hne0 y hy)).2 V).2.1
  have hlt : ∀ y ∈ C.pts, ∀ V, |fderivInProof φ y V - fderivInProof ψ₁ y V| ≤ B * measurableEqCons y V := by
    intro y hy V
    have h1 := (hb₁ y hy).2 V
    have h2 := (hb₂ y hy).2 V
    have hf := hBallMembership_7 y hy V
    calc |fderivInProof φ y V - fderivInProof ψ₁ y V| ≤ |fderivInProof φ y V| + |fderivInProof ψ₁ y V| := abs_sub _ _
      _ ≤ b₁ * measurableEqCons y V + b₂ * measurableEqCons y V := add_le_add h1.2.1 h2.2.1
      _ ≤ |b₁| * measurableEqCons y V + |b₂| * measurableEqCons y V :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
            (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
      _ = B * measurableEqCons y V := by rw [hBdefImpl]; ring
  obtain ⟨R, e, σ, -, hσ⟩ := hToConeIdentity.2.1
  set valuationBound_9 : Fin R → Space N → Space N := fun i y l => MvPolynomial.eval y (σ i l) with hAevalEqAlgebraMap_3
  have hEqnConditionIdentity : ∀ y ∈ C.pts, ∀ i, C.EqnCondition y (valuationBound_9 i y) :=
    fun y hy i => (hσ y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have hContinuousEqContinuousPi : ∀ i, Continuous (valuationBound_9 i) := fun i => continuous_pi fun l => MvPolynomial.continuous_eval _
  set P : Space N → ℝ := fun y => ∑ i, ‖endInProof_2 (fun z => (t z : ℂ)) y (valuationBound_9 i y)‖ ^ 2 with hPdef
  have hPc : ContinuousOn P S :=
    (continuousOn_finsetSum _ fun i _ => continuousOnGtNorm hAlgOfSizeIdentity.1 (hContinuousEqContinuousPi i)).mono hS0
  have hP0 : ∀ y, 0 ≤ P y := fun y => Finset.sum_nonneg fun i _ => by positivity
  have hPosOfMulPosRightIdentity : ∀ y ∈ S, t y = 0 → 0 < P y := by
    intro y hy intermediateFieldAdjoin_54
    have hy0 := hne0 y hy.1
    obtain ⟨V, hNormLeT_2, hV⟩ := hToConeSubApply y hy.1 (by
      simp only [Pi.sub_apply]
      linarith [htv y])
    have hfg : (ψ - φ) + g = fun z => -t z := by
      funext z; simp only [Pi.add_apply, Pi.sub_apply, htv z]; ring
    rw [hfg, show (fun z => -t z) = -t from rfl, fderiv_neg] at hV
    have hV' : fderiv ℝ t y V ≠ 0 := by
      intro h0; apply hV; simp [h0]
    have hdiff : DifferentiableAt ℝ t y := (hContDiffAtIdentity_10 hAlgOfSizeIdentity hy0).differentiableAt (by norm_num)
    obtain ⟨v, ⟨i, rfl⟩, hvImpl⟩ := valueNeZero_260 hdiff ((hσ y hy.1 V).1 hNormLeT_2) hV'
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hvImpl) 2⟩
  obtain ⟨τ₀, isSymmInProof_32, m, hm, hSubringGtMvPolynomial⟩ := mBound_16 hIsCompactIdentity (hAlgOfSizeIdentity.1.continuousOn.mono hS0) hPc
    (fun y _ => hP0 y) hPosOfMulPosRightIdentity
  obtain ⟨F, hF⟩ : ∃ F, ∀ y ∈ S, ∑ i, measurableEqCons y (valuationBound_9 i y) ≤ F := by
    obtain ⟨F, hF⟩ := hIsCompactIdentity.exists_bound_of_continuousOn (f := fun y => ∑ i, detIdentity (valuationBound_9 i y))
      (continuous_finsetSum _ fun i _ => continuousDetIdentity.comp (hContinuousEqContinuousPi i)).continuousOn
    refine ⟨F, fun y hy => ?_⟩
    calc ∑ i, measurableEqCons y (valuationBound_9 i y) ≤ ∑ i, detIdentity (valuationBound_9 i y) := Finset.sum_le_sum fun i _ => by
          have := (((fderivInProof_19 N 0).2 y (hne0 y hy.1)).2 (valuationBound_9 i y)).2.2.1
          rwa [hy.2, div_one] at this
      _ ≤ F := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hF y hy)
  set ε₃ := min ε₁ ε₂ with minInProof_27
  have hENNRealIdentity_6 : 0 < ε₃ := lt_min hε₁ hε₂
  have hMinLeLeftIdentity_6 : ε₃ ≤ ε₁ := min_le_left _ _
  have hMinLeRightIdentity_7 : ε₃ ≤ ε₂ := min_le_right _ _
  set ε := min (1 / 4) (ε₃ / (2 * (B + 1))) with univErase_21
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hMinLeLeftIdentity_8 : ε ≤ 1 / 4 := min_le_left _ _
  have hMulBound_44 : ε * B ≤ ε₃ / 2 := by
    have h : ε ≤ ε₃ / (2 * (B + 1)) := min_le_right _ _
    have h' : ε₃ / (2 * (B + 1)) * B ≤ ε₃ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h hB) h'
  set L := Real.log (1 / ε) with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set F' := max F 0 with submoduleZMod_137
  have hF' : 0 ≤ F' := le_max_right _ _
  set w := min (min (ε₃ / 4) (τ₀ / (2 * (L + 1)))) (ε * m / (4 * (B * F' + 1))) with starInProof_8
  have hw : 0 < w := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hLeTransIdentity_51 : w ≤ ε₃ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hSingleIdentity_8 : w * L < τ₀ := by
    have h : w ≤ τ₀ / (2 * (L + 1)) := le_trans (min_le_left _ _) (min_le_right _ _)
    have h' : w * (2 * (L + 1)) ≤ τ₀ := by rwa [le_div_iff₀ (by positivity)] at h
    linarith [mul_nonneg hw.le hL]
  have hwmImpl : B * F' < ε / (2 * w) * m := by
    have h : w ≤ ε * m / (4 * (B * F' + 1)) := min_le_right _ _
    have h' : w * (4 * (B * F' + 1)) ≤ ε * m := by rwa [le_div_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith [mul_nonneg (mul_nonneg hB hF') hw.le]
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hLogEqMulLeMulOfNonnegLeft_6 : w * Real.log 2 ≤ w := by simpa using mul_le_mul_of_nonneg_left hLogIdentity_3 hw.le
  have hκ : ContDiff ℝ ∞ (logExp_6 w) := contDiffLogExp w
  set χ : Space N → ℝ := φ - logExp_6 w ∘ t with linearMapCharpoly
  have hLogExpIdentity : ∀ z, χ z = φ z - logExp_6 w (t z) := fun z => rfl
  have hCompContDiffOnIdentity : ContDiffOnCondition χ := ⟨hValuationLeOneIffIdentity_4.1.sub (hκ.comp_contDiffOn hAlgOfSizeIdentity.1), fun c y hc => by
    rw [hLogExpIdentity, hLogExpIdentity, hValuationLeOneIffIdentity_4.2 c y hc, hAlgOfSizeIdentity.2 c y hc]⟩
  have hBallMembership_4 : ∀ y, y ≠ 0 → ∀ V, fderivInProof χ y V = fderivInProof φ y V - expInProof_93 w (t y) * (fderivInProof φ y V - fderivInProof ψ₁ y V) -
      expInProof_93 w (t y) * (1 - expInProof_93 w (t y)) / w * ‖endInProof_2 (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    have hCardBound_13 : ContDiffAt ℝ 2 (logExp_6 w) (t y) := hκ.contDiffAt.of_le h2
    have h1 : fderivInProof χ y V = fderivInProof φ y V - fderivInProof (logExp_6 w ∘ t) y V :=
      fderivIdentity_7 (hContDiffAtIdentity_10 hValuationLeOneIffIdentity_4 hy) (hCardBound_13.comp y (hContDiffAtIdentity_10 hAlgOfSizeIdentity hy)) V
    have h2' := formHeightInProof_13.2.2.1 (Space N) (logExp_6 w) t y V (hContDiffAtIdentity_10 hAlgOfSizeIdentity hy) hCardBound_13
    have h3 : fderivInProof t y V = fderivInProof φ y V - fderivInProof ψ₁ y V := fderivIdentity_7 (hContDiffAtIdentity_10 hValuationLeOneIffIdentity_4 hy) (hContDiffAtIdentity_10 hAddApplyIdentity hy) V
    rw [derivEqExp hw.ne', derivEqExp_2 hw.ne', h3] at h2'
    rw [h1, h2']
    ring
  have hform : ∀ y, y ≠ 0 → ∀ V, C.natDegreeIdentity δ χ y V = (1 - expInProof_93 w (t y)) * C.natDegreeIdentity δ φ y V +
      expInProof_93 w (t y) * C.natDegreeIdentity δ ψ₁ y V -
      expInProof_93 w (t y) * (1 - expInProof_93 w (t y)) / w * ‖endInProof_2 (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    simp only [ConeSpaceToConeEqnData.natDegreeIdentity]
    rw [hBallMembership_4 y hy V]
    ring
  have hByIdentity_193 : ∀ y ∈ S, C.SpaceConsCondition δ χ y := by
    intro y hy
    have hy0 := hne0 y hy.1
    have hLamNonneg_2 := expPos_16 w (t y)
    have hLamLeOne := expLtOne w (t y)
    set lam := expInProof_93 w (t y) with hlam
    have hk : 0 ≤ lam * (1 - lam) / w := div_nonneg (mul_nonneg hLamNonneg_2.le (by linarith)) hw.le
    rcases le_or_gt lam ε with hA | hA
    · refine hSelfOfNhdsSetIdentity y hy hy.1 χ ?_ ?_
      · have := logExpLeLog hw (s := t y) (by linarith)
        rw [hLogExpIdentity]
        linarith
      · intro V _
        rw [hBallMembership_4 y hy0 V]
        have hf := hBallMembership_7 y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).1
        have hq : 0 ≤ lam * (1 - lam) / w * ‖endInProof_2 (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have h1 : lam * (B * measurableEqCons y V) ≤ ε₁ * measurableEqCons y V := by
          calc lam * (B * measurableEqCons y V) ≤ ε * (B * measurableEqCons y V) := mul_le_mul_of_nonneg_right hA (by positivity)
            _ = (ε * B) * measurableEqCons y V := by ring
            _ ≤ (ε₃ / 2) * measurableEqCons y V := mul_le_mul_of_nonneg_right hMulBound_44 hf
            _ ≤ ε₁ * measurableEqCons y V := mul_le_mul_of_nonneg_right (by linarith) hf
        linarith [mul_le_mul_of_nonneg_left hd hLamNonneg_2.le]
    rcases le_or_gt (1 - ε) lam with hB' | hB'
    · have ht0Impl : 0 ≤ t y := sNonneg_2 hw (by linarith)
      have hg := abs_le.mp (hToConeSubApply_2 y hy0).1
      have hIsIntegralIdentity : y ∈ K := ⟨hy, by
        simp only [mem_preimage, mem_Iic]
        linarith [htv y]⟩
      refine hSelfOfNhdsSetIdentity_2 y hIsIntegralIdentity hy.1 χ ?_ ?_
      · have := logLeLogExp hw (s := t y) (by linarith)
        rw [hLogExpIdentity]
        linarith [htv y]
      · intro V _
        rw [hBallMembership_4 y hy0 V]
        have hf := hBallMembership_7 y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).2
        have hq : 0 ≤ lam * (1 - lam) / w * ‖endInProof_2 (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have hFderivIdentity_15 : fderivInProof ψ₁ y V = fderivInProof ψ y V + fderivInProof g y V := addIdentity_29 (hContDiffAtIdentity_10 hψ hy0) (hContDiffAtIdentity_10 hPlaceIdentity_4 hy0) V
        have hgl := (abs_le.mp ((hToConeSubApply_2 y hy0).2 V)).2
        have h1 : (1 - lam) * (B * measurableEqCons y V) ≤ (ε₂ / 2) * measurableEqCons y V := by
          calc (1 - lam) * (B * measurableEqCons y V) ≤ ε * (B * measurableEqCons y V) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (ε * B) * measurableEqCons y V := by ring
            _ ≤ (ε₃ / 2) * measurableEqCons y V := mul_le_mul_of_nonneg_right hMulBound_44 hf
            _ ≤ (ε₂ / 2) * measurableEqCons y V := mul_le_mul_of_nonneg_right (by linarith) hf
        have h3 : η₁ * measurableEqCons y V ≤ (ε₂ / 2) * measurableEqCons y V := mul_le_mul_of_nonneg_right hMinLeLeftIdentity_4 hf
        linarith [mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ 1 - lam)]
    have habs : |t y| < w * L := logStrictBound_13 hw hε hA hB'
    have hAlgebraicNumbersDivisibility : m ≤ P y := hSubringGtMvPolynomial y hy (by linarith)
    have hLamEqBy_17 : ε / (2 * w) ≤ lam * (1 - lam) / w := by
      rw [div_le_div_iff₀ (by positivity) hw]
      have : ε / 2 ≤ lam * (1 - lam) := by nlinarith
      linarith [mul_le_mul_of_nonneg_right this hw.le]
    have powNeZero : ∀ i, C.natDegreeIdentity δ χ y (valuationBound_9 i y) ≤
        B * measurableEqCons y (valuationBound_9 i y) - lam * (1 - lam) / w * ‖endInProof_2 (fun z => (t z : ℂ)) y (valuationBound_9 i y)‖ ^ 2 := by
      intro i
      rw [hform y hy0]
      have hf := hBallMembership_7 y hy.1 (valuationBound_9 i y)
      have h1 := (abs_le.mp ((hb₁ y hy.1).2 (valuationBound_9 i y)).1).2
      have h2 := (abs_le.mp ((hb₂ y hy.1).2 (valuationBound_9 i y)).1).2
      have h1Impl : b₁ * measurableEqCons y (valuationBound_9 i y) ≤ |b₁| * measurableEqCons y (valuationBound_9 i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have h2' : b₂ * measurableEqCons y (valuationBound_9 i y) ≤ |b₂| * measurableEqCons y (valuationBound_9 i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have hb1 : 0 ≤ |b₁| * measurableEqCons y (valuationBound_9 i y) := by positivity
      have hb2 : 0 ≤ |b₂| * measurableEqCons y (valuationBound_9 i y) := by positivity
      linarith [mul_le_mul_of_nonneg_left (h1.trans h1Impl) (by linarith : (0 : ℝ) ≤ 1 - lam),
        mul_le_mul_of_nonneg_left (h2.trans h2') hLamNonneg_2.le, mul_nonneg hLamNonneg_2.le hb1,
        mul_le_mul_of_nonneg_right hLamLeOne.le hb2]
    have hsum : ∑ i, C.natDegreeIdentity δ χ y (valuationBound_9 i y) < ∑ _i : Fin R, (0 : ℝ) := by
      rw [Finset.sum_const_zero]
      calc ∑ i, C.natDegreeIdentity δ χ y (valuationBound_9 i y)
          ≤ ∑ i, (B * measurableEqCons y (valuationBound_9 i y) -
              lam * (1 - lam) / w * ‖endInProof_2 (fun z => (t z : ℂ)) y (valuationBound_9 i y)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => powNeZero i
        _ = B * ∑ i, measurableEqCons y (valuationBound_9 i y) - lam * (1 - lam) / w * P y := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ B * F' - ε / (2 * w) * m := by
            have hF1Impl : ∑ i, measurableEqCons y (valuationBound_9 i y) ≤ F' := (hF y hy).trans (le_max_left _ _)
            have := mul_le_mul hLamEqBy_17 hAlgebraicNumbersDivisibility hm.le hk
            linarith [mul_le_mul_of_nonneg_left hF1Impl hB]
        _ < 0 := by linarith
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
    exact ((formHeightInProof_14 N n C δ hn).2.2.1 χ hCompContDiffOnIdentity y hy.1).2.2 (valuationBound_9 i y) (hEqnConditionIdentity y hy.1 i) hi
  have hPtsConditionEqBy : C.PtsCondition_2 δ χ := by
    refine ⟨hCompContDiffOnIdentity, fun y hy => ?_⟩
    obtain ⟨c, hc, y', hy', rfl⟩ := cNePts C.toCone (fun z hz c hc => ((hToConeIdentity.2.2 z hz).1 c hc).1) hy
    exact ((formHeightInProof_14 N n C δ hn).2.2.1 χ hCompContDiffOnIdentity y' hy'.1).1 c hc (hByIdentity_193 y' hy')
  refine ⟨χ, hPtsConditionEqBy, fun y hy => ⟨?_, ?_⟩⟩
  · rw [hLogExpIdentity]
    linarith [logExpNonneg_2 hw.le (t y)]
  · rw [hLogExpIdentity]
    have h1 := logExpNonpos hw (t y)
    have hg := abs_le.mp (hToConeSubApply_2 y (hne0 y hy)).1
    linarith [htv y]

end Arithmetic.Hyperbolic.Log
