import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties.Hodge
namespace NumberFieldValuationCondition_3
variable {n : ℕ} {A X Y : E n →L[ℝ] E n}
theorem addIdentity_694 (X : E n →L[ℝ] E n) (v : E n) : normLeSingle X v = (1 / 2 : ℝ) • (X v + I • X (I • v)) := rfl
theorem subIdentity_109 (X Y : E n →L[ℝ] E n) : normLeSingle (X - Y) = normLeSingle X - normLeSingle Y := ContinuousLinearMap.ext fun v => by
  simp only [addIdentity_694, ContinuousLinearMap.sub_apply, smul_sub, smul_add]
  abel
theorem addIdentity_1265 (X Y : E n →L[ℝ] E n) : normLeSingle (X + Y) = normLeSingle X + normLeSingle Y := ContinuousLinearMap.ext fun v => by
  simp only [addIdentity_694, ContinuousLinearMap.add_apply, smul_add]
  abel
theorem valueEqZero_635 (h : MatrixSingleCondition A) : normLeSingle A = 0 := ContinuousLinearMap.ext fun v => by
  rw [addIdentity_694, h v, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero, ContinuousLinearMap.zero_apply]
theorem continuousLinearMapAddIdentityEq (h : MatrixSingleCondition A) (X : E n →L[ℝ] E n) : normLeSingle (A ∘L X) = A ∘L normLeSingle X := ContinuousLinearMap.ext fun v => by
  simp only [addIdentity_694, ContinuousLinearMap.comp_apply, map_smul, map_add, h _]
theorem fderivInProof_5 {f : E n → E n} {y : E n} (h : DifferentiableAt ℂ f y) : MatrixSingleCondition (fderiv ℝ f y) := fun v => by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (fderiv ℂ f y).map_smul I v
theorem sMemEval {τ W W' : E n → E n} {y : E n} (a : AnalyticAt ℂ τ y) (w : DifferentiableAt ℝ W y) (w' : DifferentiableAt ℝ W' (τ y))
    (h : DifferentiableAt ℂ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y) : normLeSingle (fderiv ℝ W' (τ y) ∘L fderiv ℝ τ y) = fderiv ℝ τ y ∘L normLeSingle (fderiv ℝ W y) := by
  have e : fderiv ℝ τ =ᶠ[𝓝 y] ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ ∘ fderiv ℂ τ :=
    a.eventually_analyticAt.mono fun z b => (b.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have d := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ).hasFDerivAt.comp y (a.fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq e
  have g := (w'.hasFDerivAt.comp y (a.differentiableAt.restrictScalars ℝ).hasFDerivAt).fun_sub (d.clm_apply w.hasFDerivAt)
  have z := valueEqZero_635 (fderivInProof_5 h)
  rw [show fderiv ℝ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y = _ from g.fderiv, subIdentity_109, addIdentity_1265, continuousLinearMapAddIdentityEq (fderivInProof_5 a.differentiableAt), sub_eq_zero] at z
  rw [z, valueEqZero_635 (A := ContinuousLinearMap.flip _ _), add_zero]
  intro v
  show fderiv ℂ (fderiv ℂ τ) y (I • v) (W y) = I • fderiv ℂ (fderiv ℂ τ) y v (W y)
  rw [map_smul, ContinuousLinearMap.smul_apply]
variable {M : Type} [TopologicalSpace M] {c c' c'' : EtaleCoordinates n M} {x : M}
theorem ev (m : x ∈ c.source) (m' : x ∈ c'.source) : ∀ᶠ y in 𝓝 (c x), y ∈ c.target ∧ c.symm y ∈ c'.source :=
  Eventually.and (c.open_target.mem_nhds (c.map_source m)) ((c.tendsto_symm m).eventually (c'.open_source.mem_nhds m'))
theorem evalIdentity_31 (m : x ∈ c.source) (m' : x ∈ c'.source) (c'' : EtaleCoordinates n M) : c'' ∘ c.symm =ᶠ[𝓝 (c x)] (c'' ∘ c'.symm) ∘ c' ∘ c.symm :=
  (ev m m').mono fun _ h => congrArg c'' (c'.left_inv h.2).symm
theorem leftInvSourceEq (m : x ∈ c.source) (c' : EtaleCoordinates n M) : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv m)
theorem eventuallyEqFderivEqEq (m : x ∈ c.source) : algebraicIndependentEqZero c c (c x) = .id ℝ _ :=
  (EventuallyEq.fderiv_eq (f := id) (c.eventually_right_inverse' m)).trans fderiv_id
variable [ChartedSpace (E n) M]
theorem aevalDistinct (h : SourceChartAtCondition c) (h' : SourceChartAtCondition c') (m : x ∈ c.source) (m' : x ∈ c'.source) : DifferentiableAt ℂ (c' ∘ c.symm) (c x) :=
  (DifferentiableAt.comp (c x) ((leftInvSourceEq m _).symm ▸ (h' x x ⟨m', mem_chart_source _ x⟩).2) (h x x ⟨m, mem_chart_source _ x⟩).1).congr_of_eventuallyEq
    (evalIdentity_31 m (mem_chart_source _ x) c')
theorem differentiableAtGtTop (h : SourceChartAtCondition c) (h' : SourceChartAtCondition c') (m : x ∈ c.source) (m' : x ∈ c'.source) : AnalyticAtCondition_2 (c' ∘ c.symm) (c x) := (ev m m').mono fun y p => by
  have := aevalDistinct h h' (c.map_target p.1) p.2
  rwa [c.right_inv p.1] at this
theorem differentialEqAevalAeval (h : SourceChartAtCondition c) (h' : SourceChartAtCondition c') (h'' : SourceChartAtCondition c'') (m : x ∈ c.source) (m' : x ∈ c'.source) (m'' : x ∈ c''.source) :
    algebraicIndependentEqZero c' c'' (c' x) ∘L algebraicIndependentEqZero c c' (c x) = algebraicIndependentEqZero c c'' (c x) := by
  rw [algebraicIndependentEqZero, algebraicIndependentEqZero, algebraicIndependentEqZero, (evalIdentity_31 m m' c'').fderiv_eq, fderiv_comp (c x) ((leftInvSourceEq m c').symm ▸ (aevalDistinct h' h'' m' m'').restrictScalars ℝ) ((aevalDistinct h h' m m').restrictScalars ℝ), leftInvSourceEq m]
theorem evalIdentity_4 (p : SourceChartAtCondition (chartAt (E n) x)) (h : SourceChartAtCondition c) (h' : SourceChartAtCondition c') (m : x ∈ c.source) (m' : x ∈ c'.source) : chartAtInProof c (c x) ∘L toP c' (c' x) = algebraicIndependentEqZero c' c (c' x) := by
  rw [chartAtInProof, toP, c.left_inv m, c'.left_inv m', differentialEqAevalAeval h' p h m' (mem_chart_source _ x) m]

theorem _root_.ProjectiveVarieties.Hodge.etaleCoordinatesChartAtMap : NormedAddCommGroupNormedSpace_13 → EtaleCoordinatesSourceCondition := by
  intro analyticAtGtPolynomial n Z 𝓦 H
  refine ⟨fun h => ?_, fun h μ μ' ex => ?_⟩
  · have : ∀ x, ∃ (c' : EtaleCoordinates n Z.M) (W' : E n → E n), ∀ c W, 𝓦 c W x → 𝓦 c' W' x := fun x => by
      by_cases q : ∃ c W, 𝓦 c W x
      · obtain ⟨c, W, q⟩ := q
        exact ⟨c, W, fun _ _ _ => q⟩
      · exact ⟨chartAt _ x, 0, fun c W r => absurd ⟨c, W, r⟩ q⟩
    choose k V hk using this
    refine ⟨fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L chartAtInProof (k x) (k x x), fun c W x q => ?_⟩
    obtain ⟨p, m, e⟩ := H c W x q
    refine ⟨p, m, (e.and (ev m m)).mono fun y ⟨⟨s, q⟩, t, m₀⟩ => ⟨s, ?_⟩⟩
    obtain ⟨z, m, rfl⟩ : ∃ z ∈ c.source, c z = y := ⟨_, m₀, c.right_inv t⟩
    rw [c.left_inv m] at q
    obtain ⟨p', m', e'⟩ := H _ _ z (hk z c W q)
    have r := sMemEval (analyticAtGtPolynomial n _ _ _ (differentiableAtGtTop p p' m m')) (s.differentiableAt (by simp)) ((leftInvSourceEq m (k z)).symm ▸ e'.self_of_nhds.1.differentiableAt (by simp))
      (h c W _ _ z q (hk z c W q)).self_of_nhds
    rw [leftInvSourceEq m] at r
    have u : chartAtToP (fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L chartAtInProof (k x) (k x x)) c (c z) = algebraicIndependentEqZero (k z) c (k z z) ∘L fderiv ℝ (V z) (k z z) ∘L algebraicIndependentEqZero c (k z) (c z) := by
      rw [chartAtToP, c.left_inv m, ← evalIdentity_4 (Z.differentiableAtGtTop z) p p' m m', ← evalIdentity_4 (Z.differentiableAtGtTop z) p' p m' m]
      rfl
    rw [u, continuousLinearMapAddIdentityEq (A := algebraicIndependentEqZero _ _ _) (fderivInProof_5 (aevalDistinct p' p m' m)), show normLeSingle (_ ∘L algebraicIndependentEqZero c (k z) (c z)) = algebraicIndependentEqZero c (k z) (c z) ∘L _ from r, ← ContinuousLinearMap.comp_assoc,
      differentialEqAevalAeval p p' p m m' m, eventuallyEqFderivEqEq m, ContinuousLinearMap.id_comp]
  · choose k V V' l l' q using ex
    refine ⟨fun x => toP (k x) (k x x) ((V x - V' x) (k x x)), fun x => ⟨k x, (l x).1, (l x).2.1, ?_⟩⟩
    have e : chartAtEtaleCoordinates (fun x => toP (k x) (k x x) ((V x - V' x) (k x x))) (k x) =ᶠ[𝓝 (k x x)] V x - V' x :=
      ((H _ _ x (q x)).2.2.and (ev (l x).2.1 (l x).2.1)).mono fun y ⟨⟨_, r⟩, t, m₀⟩ => by
        obtain ⟨z, m, rfl⟩ : ∃ z ∈ (k x).source, k x z = y := ⟨_, m₀, (k x).right_inv t⟩
        rw [(k x).left_inv m] at r
        rw [chartAtEtaleCoordinates, (k x).left_inv m, h _ _ _ _ z (q z) r, ← evalIdentity_4 (Z.differentiableAtGtTop z) (l x).1 (l z).1 m (l z).2.1]
        rfl
    filter_upwards [e.eventuallyEq_nhds, (l x).2.2, (l' x).2.2] with y e a b
    refine ⟨(a.1.sub b.1).congr_of_eventuallyEq e, ?_⟩
    rw [e.fderiv_eq, fderiv_sub (a.1.differentiableAt (by simp)) (b.1.differentiableAt (by simp)), subIdentity_109, ← a.2, ← b.2, ← subIdentity_109, chartAtToP, chartAtToP, chartAtToP, Pi.sub_apply,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

end NumberFieldValuationCondition_3
end ProjectiveVarieties.Hodge
