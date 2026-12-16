import P.ShafarevichVarieties.CompactComplexManifolds.Regular

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory Asymptotics
open scoped ContDiff ComplexOrder InnerProductSpace

namespace ProjectiveVarieties.Hodge

namespace hMap_22

theorem aLeC {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  have hc' : b < a := not_le.1 hc
  nlinarith

theorem powBoundInProof_949 {C a b w : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (h : a ≤ C * b) (hw : C⁻¹ ≤ w) : a ^ 2 ≤ C ^ 3 * (w * b ^ 2) := by
  have h1 : a ^ 2 ≤ (C * b) ^ 2 := pow_le_pow_left₀ ha h 2
  have h2 : (C * b) ^ 2 = C ^ 3 * (C⁻¹ * b ^ 2) := by field_simp
  have h3 : C⁻¹ * b ^ 2 ≤ w * b ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))

theorem powBoundInProof_950 {C a b w : ℝ} (hC : 0 < C) (hb : 0 ≤ b) (h : b ≤ C * a) (hw : w ≤ C) : w * b ^ 2 ≤ C ^ 3 * a ^ 2 := by
  have h1 : b ^ 2 ≤ (C * a) ^ 2 := pow_le_pow_left₀ hb h 2
  have h2 : C * (C * a) ^ 2 = C ^ 3 * a ^ 2 := by ring
  exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans ((mul_le_mul_of_nonneg_left h1 hC.le).trans h2.le)

theorem integralIdentity_51 {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} (h : Integrable f μ) :
    ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re := Complex.reCLM.integral_comp_comm h

theorem valuationIdentity_2 {M B : Type} [TopologicalSpace M] [CompactSpace M] {l : Filter B} {P : M → B → Prop}
    (h : ∀ x, ∀ᶠ q in 𝓝 x ×ˢ l, P q.1 q.2) : ∀ᶠ t in l, ∀ x, P x t := by
  have key : ∀ᶠ t in l, ∀ x ∈ (Set.univ : Set M), P x t := by
    refine isCompact_univ.induction_on (p := fun S : Set M => ∀ᶠ t in l, ∀ x ∈ S, P x t) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t x hx => hx.elim
    · intro S T hST hT
      exact hT.mono fun t ht x hx => ht x (hST hx)
    · intro S T hS hT
      filter_upwards [hS, hT] with t h1 h2 x hx
      exact hx.elim (h1 x) (h2 x)
    · intro x _
      obtain ⟨U, hU, W, hW, hs⟩ := mem_prod_iff.1 (h x)
      refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, ?_⟩
      filter_upwards [hW] with t ht y hy
      exact hs (Set.mk_mem_prod hy ht)
  exact key.mono fun t ht x => ht x (Set.mem_univ x)

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem contDiffAtGt_12 {a : E n → V →L[ℂ] V} {u : E n → V} {y : E n} (ha : ContDiffAt ℝ ∞ a y)
    (hu : ContDiffAt ℝ ∞ u y) : ContDiffAt ℝ ∞ (fun z => a z (u z)) y := by
  have h0 : ContDiff ℂ ∞ fun p : (V →L[ℂ] V) × V => p.1 p.2 := contDiff_fst.clm_apply contDiff_snd
  exact (h0.restrict_scalars ℝ).contDiffAt.comp y (ha.prodMk hu)

variable [FiniteDimensional ℂ V] {G : NormedAddCommGroupNormedSpaceCond n V} {Z : submonoidInProof_2 n}

theorem repGt_6 (d1 : SubmonoidIsLocalizationCondition) (d2 : SubmonoidConditionRepCondition) (d3 : SubmonoidConditionSourceCondition) {u : Z.M → V} (hu : SourceContDiffAtCondition_2 (G.rep u)) :
    SourceContDiffAtCondition_2 (G.rep fun x => G.σ (Z.g x) (u x)) := by
  obtain ⟨-, h2, h3, -⟩ := d2 n V G Z
  obtain ⟨-, t2, -, univPiFinset, -⟩ := d3 n V G Z
  refine h2 _ fun x => ?_
  have hc : SourceChartAtCondition_2 (chartAt (E n) x) := ((d1 n Z).1 _ (Z.differentiableAtGtTop x)).1
  refine ⟨chartAt (E n) x, hc, mem_chart_source _ x, ?_⟩
  have hx := mem_chart_target (E n) x
  have ha : SourceContDiffAtCondition_2 (G.toPChartAt fun x : Z.M => G.σ (Z.g x)) := univPiFinset _ (by simp)
  have h := contDiffAtGt_12 (((t2 _ hc _ hx).1 _).1 ha) ((h3 u hu).2 _ hc _ hx).1
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E n) x).open_target.mem_nhds hx] with y hy
  exact ((t2 _ hc y hy).1 (fun x : Z.M => G.σ (Z.g x))).2.1 u

theorem detIdentity_67 (l : MatrixConditionSubmonoidSingleData) (x : Z.M) (w : ℂ) : (w / (Z.g x).det).re = w.re / (Z.g x).det.re := by
  obtain ⟨-, h2, -⟩ := (l.EvalEvalCondition n).2.1 _ (Z.pos x)
  conv_lhs => rw [h2, div_ofReal_re]

theorem powEqFinrank (l : MatrixConditionSubmonoidSingleData) (u : Z.M → V) (x : Z.M) :
    idealEqLog G Z u x ^ 2 = (G.q (u x) (G.σ (Z.g x) (u x)) / (Z.g x).det).re := by
  refine Real.sq_sqrt ?_
  rw [detIdentity_67 l]
  refine div_nonneg ?_ ((l.EvalEvalCondition n).2.1 _ (Z.pos x)).1.le
  by_cases h : u x = 0
  · simp [h]
  · exact ((l.AddValuationCondition n V G _ (Z.pos x)).2.2.1 _ h).le

theorem repEqToP (l : MatrixConditionSubmonoidSingleData) (u : Z.M → V) (c : EtaleCoordinates n Z.M) (y : E n) :
    (G.q (G.rep u c y) (G.rep (fun x => G.σ (Z.g x) (u x)) c y)).re =
      (toP c y).det * (Z.g (c.symm y)).det.re * idealEqLog G Z u (c.symm y) ^ 2 := by
  have h1 := ((l.EvalEvalCondition n).2.1 _ (Z.pos (c.symm y))).1.ne'
  have h3 : G.q (G.rep u c y) (G.rep (fun x => G.σ (Z.g x) (u x)) c y) =
      (((toP c y).det : ℝ) : ℂ) * G.q (u (c.symm y)) (G.σ (Z.g (c.symm y)) (u (c.symm y))) :=
    (l.G2 n V G).2.2.2.2.1 (toP c y) (u (c.symm y)) (G.σ (Z.g (c.symm y)) (u (c.symm y)))
  rw [powEqFinrank l, h3, re_ofReal_mul, detIdentity_67 l]
  field_simp

omit [FiniteDimensional ℂ V] in
theorem valueNonneg (u : Z.M → V) (x : Z.M) : 0 ≤ idealEqLog G Z u x := Real.sqrt_nonneg _

theorem detLog (valueEqZero_18 : PairPtsCondition) (c : EtaleCoordinates n Z.M) (x : Z.M) (hc : SourceChartAtCondition_2 c) (hx : x ∈ c.source) :
    ∃ C > (0 : ℝ), ∀ᶠ x' in 𝓝 x, ∀ u : Z.M → V,
      ‖G.rep u c (c x')‖ ≤ C * idealEqLog G Z u x' ∧ idealEqLog G Z u x' ≤ C * ‖G.rep u c (c x')‖ := by
  obtain ⟨A, hA, hs, hK⟩ := local_compact_nhds (c.open_target.mem_nhds (c.map_source hx))
  obtain ⟨C, hC, hb⟩ := (valueEqZero_18 n V G Z).2 c A hc hK hs
  refine ⟨C, hC, ?_⟩
  filter_upwards [(c.continuousAt hx).preimage_mem_nhds hA, c.open_source.mem_nhds hx] with x' h1 h2 u
  have := (hb _ h1).1 u
  rwa [c.left_inv h2] at this

section
variable (l : MatrixConditionSubmonoidSingleData) (d1 : SubmonoidIsLocalizationCondition) (d2 : SubmonoidConditionRepCondition) (d3 : SubmonoidConditionSourceCondition) (valueEqZero_18 : PairPtsCondition) (K : ModelInProof G Z)
include l d1 d2 d3 valueEqZero_18

theorem subringLeCard (s : K.S) : Continuous (idealEqLog G Z (K.ι s)) ∧ ‖s‖ ^ 2 = ∫ x, idealEqLog G Z (K.ι s) x ^ 2 ∂K.μ := by
  haveI := K.integralIdentity.1
  have hu : SourceContDiffAtCondition_2 (G.rep (K.ι s)) := (K.range _).1 ⟨s, rfl⟩
  have hF := ((valueEqZero_18 n V G Z).1 _ _ hu (repGt_6 d1 d2 d3 hu)).1
  refine ⟨Real.continuous_sqrt.comp (Complex.continuous_re.comp hF), ?_⟩
  have fractionRingMvPolynomial_13 : Integrable (fun x => G.q (K.ι s x) (G.σ (Z.g x) (K.ι s x)) / (Z.g x).det) K.μ :=
    integrableOn_univ.1 (hF.continuousOn.integrableOn_compact isCompact_univ)
  simp only [powEqFinrank l]
  rw [integralIdentity_51 fractionRingMvPolynomial_13, ← K.inner s s]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) s).symm

theorem integrableGtPow_7 (s : K.S) : Integrable (fun x => idealEqLog G Z (K.ι s) x ^ 2) K.μ := by
  haveI := K.integralIdentity.1
  exact integrableOn_univ.1 (((subringLeCard l d1 d2 d3 valueEqZero_18 K s).1.pow 2).continuousOn.integrableOn_compact isCompact_univ)

theorem lieSubalgebraLeCard (s s' : K.S) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, idealEqLog G Z (K.ι s') x ≤ ε * idealEqLog G Z (K.ι s) x) :
    ‖s'‖ ≤ ε * ‖s‖ := by
  refine aLeC (by positivity) ?_
  rw [mul_pow, (subringLeCard l d1 d2 d3 valueEqZero_18 K s).2, (subringLeCard l d1 d2 d3 valueEqZero_18 K s').2, ← integral_const_mul]
  refine integral_mono (integrableGtPow_7 l d1 d2 d3 valueEqZero_18 K s') ((integrableGtPow_7 l d1 d2 d3 valueEqZero_18 K s).const_mul _) fun x => ?_
  show idealEqLog G Z (K.ι s') x ^ 2 ≤ ε ^ 2 * idealEqLog G Z (K.ι s) x ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (valueNonneg _ _) (h x) 2

theorem normLeReal (s : K.S) (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ x, idealEqLog G Z (K.ι s) x ≤ δ) :
    ‖s‖ ≤ (K.μ.real Set.univ + 1) * δ := by
  haveI := K.integralIdentity.1
  have hm : 0 ≤ K.μ.real Set.univ := measureReal_nonneg
  refine aLeC (by positivity) ?_
  have h1 : ∫ x, idealEqLog G Z (K.ι s) x ^ 2 ∂K.μ ≤ ∫ _x, δ ^ 2 ∂K.μ :=
    integral_mono (integrableGtPow_7 l d1 d2 d3 valueEqZero_18 K s) (integrable_const _) fun x => pow_le_pow_left₀ (valueNonneg _ _) (h x) 2
  rw [integral_const, smul_eq_mul] at h1
  rw [(subringLeCard l d1 d2 d3 valueEqZero_18 K s).2, mul_pow]
  exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

theorem repBound (c : EtaleCoordinates n Z.M) (A : Set (E n)) (hc : SourceChartAtCondition_2 c) (hA : IsCompact A) (hs : A ⊆ c.target) :
    ∃ D ≥ (0 : ℝ), ∀ s : K.S,
      ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 ≤ D * ∫ x in c.symm '' A, idealEqLog G Z (K.ι s) x ^ 2 ∂K.μ ∧
      ∫ x in c.symm '' A, idealEqLog G Z (K.ι s) x ^ 2 ∂K.μ ≤ D * ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 := by
  obtain ⟨p1, p2⟩ := valueEqZero_18 n V G Z
  obtain ⟨C, hC, hb⟩ := p2 c A hc hA hs
  refine ⟨C ^ 3, by positivity, fun s => ?_⟩
  haveI := K.integralIdentity.1
  have hu : SourceContDiffAtCondition_2 (G.rep (K.ι s)) := (K.range _).1 ⟨s, rfl⟩
  have hvImpl := repGt_6 d1 d2 d3 hu
  obtain ⟨hF, hI⟩ := p1 _ _ hu hvImpl
  have hA' : IsCompact (c.symm '' A) := hA.image_of_continuousOn (c.continuousOn_symm.mono hs)
  have hsub : c.symm '' A ⊆ c.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.map_target (hs hy)
  have himgImpl : c '' (c.symm '' A) = A := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [c.right_inv (hs hz)]
      exact hz
    · intro hy
      exact ⟨_, ⟨y, hy, rfl⟩, c.right_inv (hs hy)⟩
  have e1 := hI K.μ K.integralIdentity c hc _ hsub hA'.measurableSet
  rw [himgImpl] at e1
  have isUnitComap : ContinuousOn (G.rep (K.ι s) c) A := fun y hy =>
    (((d2 n V G Z).2.2.1 _ hu).2 c hc y (hs hy)).1.continuousAt.continuousWithinAt
  have comapIffValuation : ContinuousOn (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c) A := fun y hy =>
    (((d2 n V G Z).2.2.1 _ hvImpl).2 c hc y (hs hy)).1.continuousAt.continuousWithinAt
  have isAdicCompleteIdeal : ContinuousOn (fun y => G.q (G.rep (K.ι s) c y) (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c y)) A :=
    (G.q.continuous.comp_continuousOn isUnitComap).clm_apply comapIffValuation
  have iq : IntegrableOn (fun y => G.q (G.rep (K.ι s) c y) (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c y)) A :=
    isAdicCompleteIdeal.integrableOn_compact hA
  have fractionRingMvPolynomial_13 : IntegrableOn (fun x => G.q (K.ι s x) (G.σ (Z.g x) (K.ι s x)) / (Z.g x).det) (c.symm '' A) K.μ :=
    hF.continuousOn.integrableOn_compact hA'
  have e2 : ∫ x in c.symm '' A, idealEqLog G Z (K.ι s) x ^ 2 ∂K.μ =
      ∫ y in A, (G.q (G.rep (K.ι s) c y) (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c y)).re := by
    rw [integralIdentity_51 iq, ← e1, ← integralIdentity_51 fractionRingMvPolynomial_13]
    simp only [powEqFinrank l]
  have hIntegrableOnIdentity : IntegrableOn (fun y => (G.q (G.rep (K.ι s) c y) (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c y)).re) A :=
    (Complex.continuous_re.comp_continuousOn isAdicCompleteIdeal).integrableOn_compact hA
  have valuationEqOne_8 : IntegrableOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) A := (isUnitComap.norm.pow 2).integrableOn_compact hA
  rw [e2, ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine setIntegral_mono_on valuationEqOne_8 (hIntegrableOnIdentity.const_mul _) hA.measurableSet fun y hy => ?_
    obtain ⟨b1Impl, b2Impl, -⟩ := hb y hy
    rw [repEqToP l]
    exact powBoundInProof_949 hC (norm_nonneg _) (b1Impl _).1 b2Impl
  · refine setIntegral_mono_on hIntegrableOnIdentity (valuationEqOne_8.const_mul _) hA.measurableSet fun y hy => ?_
    obtain ⟨b1Impl, -, b3Impl⟩ := hb y hy
    rw [repEqToP l]
    exact powBoundInProof_950 hC (valueNonneg _ _) (b1Impl _).2 b3Impl

theorem boundBound_2 (c : EtaleCoordinates n Z.M) (A : Set (E n)) (hc : SourceChartAtCondition_2 c) (hA : IsCompact A) (hs : A ⊆ c.target) :
    ∃ C ≥ (0 : ℝ), ∀ s : K.S, ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 ≤ C * ‖s‖ ^ 2 ∧
      ∀ f : E n → V, IsCompactContDiffCondition A f → K.ι s = G.ext c f → ‖s‖ ≤ C * l2Impl f := by
  obtain ⟨D, hD0, hD⟩ := repBound l d1 d2 d3 valueEqZero_18 K c A hc hA hs
  have hRatFuncIdentity_2 : 0 ≤ D := hD0
  refine ⟨D + 1, by positivity, fun s => ⟨?_, fun f hf he => ?_⟩⟩
  · have h1 : ∫ x in c.symm '' A, idealEqLog G Z (K.ι s) x ^ 2 ∂K.μ ≤ ‖s‖ ^ 2 := by
      rw [(subringLeCard l d1 d2 d3 valueEqZero_18 K s).2]
      exact setIntegral_le_integral (integrableGtPow_7 l d1 d2 d3 valueEqZero_18 K s) (Eventually.of_forall fun x => sq_nonneg _)
    refine (hD s).1.trans ((mul_le_mul_of_nonneg_left h1 hRatFuncIdentity_2).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have z : ∀ x, x ∉ c.symm '' A → idealEqLog G Z (K.ι s) x ^ 2 = 0 := by
      intro x hx
      have h0 : K.ι s x = 0 := by
        rw [he]
        unfold NormedAddCommGroupNormedSpaceCond.ext
        by_cases hx' : x ∈ c.source
        · rw [Set.indicator_of_mem hx', hf.2.2 (c x) fun h => hx ⟨_, h, c.left_inv hx'⟩, map_zero]
        · exact Set.indicator_of_notMem hx' _
      simp [idealEqLog, h0]
    have e1 : ‖s‖ ^ 2 = ∫ x in c.symm '' A, idealEqLog G Z (K.ι s) x ^ 2 ∂K.μ := by
      rw [(subringLeCard l d1 d2 d3 valueEqZero_18 K s).2]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero z).symm
    have z' : ∀ y, y ∉ A → ‖f y‖ ^ 2 = 0 := fun y hy => by simp [hf.2.2 y hy]
    have e2 : ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 := by
      refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero z')
      refine setIntegral_congr_fun hA.measurableSet fun y hy => ?_
      simp only [he, ((d2 n V G Z).2.2.2 c A f hc hs hf).2.1 y (hs hy)]
    have toNNRealSubmodule : 0 ≤ ∫ y, ‖f y‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
    have e3Impl : l2Impl f ^ 2 = ∫ y, ‖f y‖ ^ 2 := Real.sq_sqrt toNNRealSubmodule
    have powBoundInProof_3 : 0 ≤ l2Impl f := Real.sqrt_nonneg _
    refine aLeC (by positivity) ?_
    rw [mul_pow, e3Impl, e1]
    refine (hD s).2.trans ?_
    rw [e2]
    exact mul_le_mul_of_nonneg_right (by nlinarith) toNNRealSubmodule

theorem normLeRep (m : ℕ) (c : Fin m → EtaleCoordinates n Z.M) (A : Fin m → Set (E n))
    (h : ∀ j, SourceChartAtCondition_2 (c j) ∧ IsCompact (A j) ∧ A j ⊆ (c j).target) (hcov : ∀ x, ∃ j, x ∈ (c j).source ∧ c j x ∈ A j) :
    ∃ C : ℝ, ∀ s : K.S, ‖s‖ ^ 2 ≤ C * ∑ j, ∫ y in A j, ‖G.rep (K.ι s) (c j) y‖ ^ 2 := by
  choose D hD0 hD using fun j => repBound l d1 d2 d3 valueEqZero_18 K (c j) (A j) (h j).1 (h j).2.1 (h j).2.2
  refine ⟨∑ j, D j, fun s => ?_⟩
  have hm : ∀ j, MeasurableSet ((c j).symm '' A j) := fun j =>
    ((h j).2.1.image_of_continuousOn ((c j).continuousOn_symm.mono (h j).2.2)).measurableSet
  have hi := integrableGtPow_7 l d1 d2 d3 valueEqZero_18 K s
  have h1 : ∫ x, idealEqLog G Z (K.ι s) x ^ 2 ∂K.μ ≤
      ∫ x, ∑ j, ((c j).symm '' A j).indicator (fun x => idealEqLog G Z (K.ι s) x ^ 2) x ∂K.μ := by
    refine integral_mono hi (integrable_finset_sum _ fun j _ => hi.indicator (hm j)) fun x => ?_
    obtain ⟨j, hj, hj'⟩ := hcov x
    have hx : x ∈ (c j).symm '' A j := ⟨_, hj', (c j).left_inv hj⟩
    refine le_trans (le_of_eq (Set.indicator_of_mem hx fun x => idealEqLog G Z (K.ι s) x ^ 2).symm) ?_
    exact Finset.single_le_sum (f := fun j => ((c j).symm '' A j).indicator (fun x => idealEqLog G Z (K.ι s) x ^ 2) x)
      (fun k _ => Set.indicator_nonneg (fun y _ => sq_nonneg _) x) (Finset.mem_univ j)
  rw [integral_finset_sum _ fun j _ => hi.indicator (hm j)] at h1
  rw [(subringLeCard l d1 d2 d3 valueEqZero_18 K s).2, Finset.mul_sum]
  refine h1.trans (Finset.sum_le_sum fun j _ => ?_)
  rw [integral_indicator (hm j)]
  exact (hD j s).2.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := D) (fun k _ => hD0 k) (Finset.mem_univ j)) (integral_nonneg fun y => sq_nonneg _))

theorem subringIff_18 {B : Type} (F : Filter B) (ρ : B → ℝ) (hρ : ∀ t, 0 ≤ ρ t) (X : B → K.S →L[ℂ] K.S)
    (hX : ∀ x, ∃ c : EtaleCoordinates n Z.M, SourceChartAtCondition_2 c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ F, ∀ s,
      ‖G.rep (K.ι (X q.2 s)) c q.1‖ ≤ ε * ρ q.2 * ‖G.rep (K.ι s) c q.1‖) : X =o[F] ρ := by
  refine IsLittleO.of_bound fun ε hε => ?_
  have key : ∀ᶠ t in F, ∀ x, ∀ s, idealEqLog G Z (K.ι (X t s)) x ≤ (ε * ρ t) * idealEqLog G Z (K.ι s) x := by
    refine valuationIdentity_2 (P := fun x t => ∀ s, idealEqLog G Z (K.ι (X t s)) x ≤ (ε * ρ t) * idealEqLog G Z (K.ι s) x) fun x => ?_
    obtain ⟨c, hc, hx, h⟩ := hX x
    obtain ⟨C, hC, hb⟩ := detLog (G := G) valueEqZero_18 c x hc hx
    have hC' : 0 < C := hC
    have t1 : Tendsto (fun q : Z.M × B => (c q.1, q.2)) (𝓝 x ×ˢ F) (𝓝 (c x) ×ˢ F) :=
      ((c.continuousAt hx).tendsto.comp tendsto_fst).prodMk tendsto_snd
    filter_upwards [t1.eventually (h (ε / C ^ 2) (by positivity)), tendsto_fst.eventually hb] with q a b s
    have r := hρ q.2
    calc idealEqLog G Z (K.ι (X q.2 s)) q.1 ≤ C * ‖G.rep (K.ι (X q.2 s)) c (c q.1)‖ := (b _).2
      _ ≤ C * (ε / C ^ 2 * ρ q.2 * (C * idealEqLog G Z (K.ι s) q.1)) :=
        mul_le_mul_of_nonneg_left ((a s).trans (mul_le_mul_of_nonneg_left (b _).1 (by positivity))) hC'.le
      _ = _ := by field_simp
  filter_upwards [key] with t ht
  have r := hρ t
  rw [Real.norm_of_nonneg r]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s =>
    lieSubalgebraLeCard l d1 d2 d3 valueEqZero_18 K s (X t s) _ (by positivity) fun x => ht x s

theorem coeffMemW_2 {B : Type} (F : Filter B) (ρ : B → ℝ) (hρ : ∀ t, 0 ≤ ρ t) (s : B → K.S)
    (hX : ∀ x, ∃ c : EtaleCoordinates n Z.M, SourceChartAtCondition_2 c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ F,
      ‖G.rep (K.ι (s q.2)) c q.1‖ ≤ ε * ρ q.2) : s =o[F] ρ := by
  refine IsLittleO.of_bound fun ε hε => ?_
  have hm : 0 ≤ K.μ.real Set.univ := measureReal_nonneg
  have key : ∀ᶠ t in F, ∀ x, idealEqLog G Z (K.ι (s t)) x ≤ ε / (K.μ.real Set.univ + 1) * ρ t := by
    refine valuationIdentity_2 (P := fun x t => idealEqLog G Z (K.ι (s t)) x ≤ ε / (K.μ.real Set.univ + 1) * ρ t) fun x => ?_
    obtain ⟨c, hc, hx, h⟩ := hX x
    obtain ⟨C, hC, hb⟩ := detLog (G := G) valueEqZero_18 c x hc hx
    have hC' : 0 < C := hC
    have t1 : Tendsto (fun q : Z.M × B => (c q.1, q.2)) (𝓝 x ×ˢ F) (𝓝 (c x) ×ˢ F) :=
      ((c.continuousAt hx).tendsto.comp tendsto_fst).prodMk tendsto_snd
    filter_upwards [t1.eventually (h (ε / (K.μ.real Set.univ + 1) / C) (by positivity)), tendsto_fst.eventually hb]
      with q a b
    calc idealEqLog G Z (K.ι (s q.2)) q.1 ≤ C * ‖G.rep (K.ι (s q.2)) c (c q.1)‖ := (b _).2
      _ ≤ C * (ε / (K.μ.real Set.univ + 1) / C * ρ q.2) := mul_le_mul_of_nonneg_left a hC'.le
      _ = _ := by field_simp
  filter_upwards [key] with t ht
  have r := hρ t
  rw [Real.norm_of_nonneg r]
  refine (normLeReal l d1 d2 d3 valueEqZero_18 K (s t) _ (by positivity) ht).trans (le_of_eq ?_)
  field_simp

end

end hMap_22

theorem boundBoundSubringIffMap : MatrixConditionSubmonoidSingleData → SubmonoidIsLocalizationCondition → SubmonoidConditionRepCondition → SubmonoidConditionSourceCondition → PairPtsCondition → ContinuousEtaleCoordinatesCondition := by
  intro l d1 d2 d3 valueEqZero_18 n V _ _ _ G Z K
  exact ⟨hMap_22.subringLeCard l d1 d2 d3 valueEqZero_18 K, hMap_22.lieSubalgebraLeCard l d1 d2 d3 valueEqZero_18 K, hMap_22.boundBound_2 l d1 d2 d3 valueEqZero_18 K, hMap_22.normLeRep l d1 d2 d3 valueEqZero_18 K,
    fun _ F ρ hρ => ⟨hMap_22.subringIff_18 l d1 d2 d3 valueEqZero_18 K F ρ hρ, hMap_22.coeffMemW_2 l d1 d2 d3 valueEqZero_18 K F ρ hρ⟩⟩

end ProjectiveVarieties.Hodge
