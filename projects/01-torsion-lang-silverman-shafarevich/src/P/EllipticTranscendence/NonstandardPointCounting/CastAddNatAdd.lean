import P.EllipticTranscendence.NonstandardPointCounting.AnalyticAtBase

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory

noncomputable section

open Filter Topology

theorem analyticAtInProof_39 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F)
    (haddImpl : ∀ x y, f (x + y) = f x + f y) (hsmulImpl : ∀ (c : ℂ) x, f (c • x) = c • f x) (x : E) :
    AnalyticAt ℂ f x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := f, map_add' := haddImpl, map_smul' := fun c y => hsmulImpl c y } : E →ₗ[ℂ] F)).analyticAt x

theorem fderivEqDeriv_5 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ}
    {w : E} (h : DifferentiableAt ℂ F w) (v : E) :
    fderiv ℂ F w v = deriv (fun u : ℂ => F (w + u • v)) 0 := by
  have hl : HasDerivAt (fun u : ℂ => w + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have hF := h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact hF.deriv.symm

theorem powStrictBound_79 {T : ℕ → ℝ} (hT : Tendsto T filterInProof_5 atTop) {η : ℝ} (hη : 0 < η) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ m in filterInProof_5, T m ^ (-η) < ε :=
  ((tendsto_rpow_neg_atTop hη).comp hT).eventually (gt_mem_nhds hε)

theorem lamStrictBound_4 {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in filterInProof_5, ‖π.lam m‖ < ε := by
  have := π.tendstoGtLam_3.eventually (Metric.ball_mem_nhds (0 : Fin π.r → ℂ) hε)
  simpa using this

theorem subringGtNorm_2 {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T filterInProof_5 atTop) {S : SequenceOfBlowups_2 N ℓ} {π : IdealIndRenameBindData ℓ}
    (hA : IntegralIdentityLogCondition T π S) {ε : ℝ} (hε : 0 < ε) : subringInProof_3 S (fun m x => ‖π.isUnitIffEval m x.2‖ < ε) := by
  filter_upwards [hA 1, powStrictBound_79 hT one_pos hε] with m h1 h2 x hx
  exact (h1 x hx).trans_lt h2

theorem continuousArg {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) : Continuous (π.arg (N := N) m) := by
  unfold IdealIndRenameBindData.arg IdealIndRenameBindData.isUnitIffEval eeImpl
  fun_prop

def argInProof_7 {a b a' b' N : ℕ} (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) : (Fin a → ℂ) × (Fin b → ℂ) × (Fin N → ℂ) :=
  ((R (w.1, w.2.1)).1, (R (w.1, w.2.1)).2, w.2.2)

theorem analyticAtInProof_48 {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)}
    {w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)} (hR : AnalyticAt ℂ R (w.1, w.2.1)) :
    AnalyticAt ℂ (argInProof_7 R) w := by
  have hp : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => (w.1, w.2.1)) w :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have h : AnalyticAt ℂ (fun w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ) => R (w.1, w.2.1)) w :=
    hR.comp_of_eq hp rfl
  exact (analyticAt_fst.comp h).prod ((analyticAt_snd.comp h).prod
    (analyticAt_snd.comp analyticAt_snd))

theorem argInProof_10 {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (hR0Impl : R 0 = 0)
    (v : Fin N → ℂ) : argInProof_7 R ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v) = (0, 0, v) := by
  have h00Impl : R (0, 0) = 0 := hR0Impl
  simp [argInProof_7, h00Impl]

theorem argInProof_9 {a b a' b' N : ℕ}
    {R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ)} (hR0Impl : R 0 = 0) :
    argInProof_7 (N := N) R 0 = 0 := by
  exact argInProof_10 (N := N) hR0Impl 0

theorem argInProof_11 {a b a' b' N : ℕ}
    (R : (Fin a' → ℂ) × (Fin b' → ℂ) → (Fin a → ℂ) × (Fin b → ℂ))
    (w : (Fin a' → ℂ) × (Fin b' → ℂ) × (Fin N → ℂ)) (u : ℂ) (v : Fin N → ℂ) :
    argInProof_7 R (w + u • ((0 : Fin a' → ℂ), (0 : Fin b' → ℂ), v)) =
      argInProof_7 R w + u • ((0 : Fin a → ℂ), (0 : Fin b → ℂ), v) := by
  simp [argInProof_7]

theorem argIdentity_2 {N ℓ : ℕ} {π' π : IdealIndRenameBindData ℓ}
    {R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ)} {m : ℕ}
    (hm : ∀ E : Fin ℓ → ℂ, (π.lam m, π.isUnitIffEval m E) = R (π'.lam m, π'.isUnitIffEval m E)) (y : X N ℓ) :
    argInProof_7 R (π'.arg m y) = π.arg m y := by
  simp only [argInProof_7, IdealIndRenameBindData.arg]
  rw [← hm y.2]

def eNNRealIdentity {ℓ : ℕ} (π₁ π₂ : IdealIndRenameBindData ℓ) : IdealIndRenameBindData ℓ where
  r := π₁.r + π₂.r
  p := π₁.p + π₂.p
  lam m := Fin.append (π₁.lam m) (π₂.lam m)
  c m := Fin.append (π₁.c m) (π₂.c m)
  κ := Fin.append π₁.κ π₂.κ
  algebraMapDistinct_2 m j := by
    refine Fin.addCases (motive := fun j => Fin.append (π₁.c m) (π₂.c m) j ≠ 0)
      (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact π₁.algebraMapDistinct_2 m i
    · rw [Fin.append_right]; exact π₂.algebraMapDistinct_2 m i
  tendstoGtLam_3 := by
    refine tendsto_pi_nhds.2 fun j => ?_
    refine Fin.addCases
      (motive := fun j => Tendsto (fun m => Fin.append (π₁.lam m) (π₂.lam m) j) filterInProof_5 (𝓝 0))
      (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π₁.tendstoGtLam_3 i
    · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 π₂.tendstoGtLam_3 i

variable {ℓ : ℕ}

theorem lamIdentity_89 (π₁ π₂ : IdealIndRenameBindData ℓ) (m : ℕ) (i : Fin π₁.r) :
    (eNNRealIdentity π₁ π₂).lam m (Fin.castAdd π₂.r i) = π₁.lam m i := Fin.append_left _ _ _

theorem lamIdentity_140 (π₁ π₂ : IdealIndRenameBindData ℓ) (m : ℕ) (i : Fin π₂.r) :
    (eNNRealIdentity π₁ π₂).lam m (Fin.natAdd π₁.r i) = π₂.lam m i := Fin.append_right _ _ _

theorem natAddIdentity_15 (π₁ π₂ : IdealIndRenameBindData ℓ) (m : ℕ) (i : Fin π₂.p) :
    (eNNRealIdentity π₁ π₂).c m (Fin.natAdd π₁.p i) = π₂.c m i := Fin.append_right _ _ _

theorem natAddIdentity_12 (π₁ π₂ : IdealIndRenameBindData ℓ) (i : Fin π₂.p) :
    (eNNRealIdentity π₁ π₂).κ (Fin.natAdd π₁.p i) = π₂.κ i := Fin.append_right _ _ _

theorem castAddIdentity_12 (π₁ π₂ : IdealIndRenameBindData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₁.p) :
    (eNNRealIdentity π₁ π₂).isUnitIffEval m E (Fin.castAdd π₂.p j) = π₁.isUnitIffEval m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.castAdd π₂.p j) *
      eeImpl (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.castAdd π₂.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_left, Fin.append_left]; rfl

theorem natAddIdentity_13 (π₁ π₂ : IdealIndRenameBindData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin π₂.p) :
    (eNNRealIdentity π₁ π₂).isUnitIffEval m E (Fin.natAdd π₁.p j) = π₂.isUnitIffEval m E j := by
  show Fin.append (π₁.c m) (π₂.c m) (Fin.natAdd π₁.p j) *
      eeImpl (∑ i, ((Fin.append π₁.κ π₂.κ (Fin.natAdd π₁.p j) i : ℚ) : ℂ) * E i) = _
  rw [Fin.append_right, Fin.append_right]; rfl

theorem castAddAnalyticAt (π₁ π₂ : IdealIndRenameBindData ℓ) : DepSubmoduleSubgroupEquivDepData (eNNRealIdentity π₁ π₂) π₁ := by
  refine ⟨fun w => (fun i => w.1 (Fin.castAdd π₂.r i), fun j => w.2 (Fin.castAdd π₂.p j)),
    analyticAtInProof_39 _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (lamIdentity_89 π₁ π₂ m i).symm)
    (funext fun j => (castAddIdentity_12 π₁ π₂ m E j).symm)

theorem natAddAnalyticAt (π₁ π₂ : IdealIndRenameBindData ℓ) : DepSubmoduleSubgroupEquivDepData (eNNRealIdentity π₁ π₂) π₂ := by
  refine ⟨fun w => (fun i => w.1 (Fin.natAdd π₁.r i), fun j => w.2 (Fin.natAdd π₁.p j)),
    analyticAtInProof_39 _ (fun _ _ => rfl) (fun _ _ => rfl) 0, rfl, Eventually.of_forall fun m E => ?_⟩
  exact Prod.ext (funext fun i => (lamIdentity_140 π₁ π₂ m i).symm)
    (funext fun j => (natAddIdentity_13 π₁ π₂ m E j).symm)

theorem filterUpwardsNormNonneg {N : ℕ} {T : ℕ → ℝ} {S : SequenceOfBlowups_2 N ℓ} {π₁ π₂ : IdealIndRenameBindData ℓ} (h₁ : IntegralIdentityLogCondition T π₁ S)
    (h₂ : ∀ C : ℝ, subringInProof_3 S (fun m x => ∀ j, ‖π₂.isUnitIffEval m x.2 j‖ ≤ T m ^ (-C))) :
    IntegralIdentityLogCondition T (eNNRealIdentity π₁ π₂) S := by
  intro C
  filter_upwards [h₁ C, h₂ C] with m hm₁ hm₂ x hx
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (hm₁ x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (motive := fun j => ‖(eNNRealIdentity π₁ π₂).isUnitIffEval m x.2 j‖ ≤ T m ^ (-C))
    (fun i => ?_) (fun i => ?_) j
  · rw [castAddIdentity_12]; exact (norm_le_pi_norm _ i).trans (hm₁ x hx)
  · rw [natAddIdentity_13]; exact hm₂ x hx i

theorem metricEventuallyNhdsIffBall : UnlikelyIntersections.F.TendstoFilterCondition_10 := by
  intro N ℓ T hT S π Q hB hA hQ
  obtain ⟨ε, hε, hDetFinThree_5⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  obtain ⟨η, hη, hToContinuousLinearMap⟩ := hB
  filter_upwards [lamStrictBound_4 π hε, subringGtNorm_2 hT hA hε, powStrictBound_79 hT hη hε, hToContinuousLinearMap]
    with m h1 h2 h3 h4 x hx
  have hw : π.arg m x ∈ Metric.ball (0 : π.W N) ε := by
    rw [mem_ball_zero_iff]
    show ‖(π.lam m, π.isUnitIffEval m x.2, x.1)‖ < ε
    simp only [Prod.norm_mk]
    exact max_lt h1 (max_lt (h2 x hx) ((h4 x hx).trans_lt h3))
  exact ((continuousArg π m).continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds hw)).mono
    fun y hy => hDetFinThree_5 _ hy

theorem argInProof_6 : UnlikelyIntersections.F.AnalyticAtCondition_18 := UnlikelyIntersections.F.analyticAtFilterUpwards

theorem filterUpwardsNormLePiNorm : UnlikelyIntersections.F.SequenceOfBlowupsCondition_4 := by
  intro N ℓ T S π₁ π₂
  refine ⟨eNNRealIdentity π₁ π₂, castAddAnalyticAt π₁ π₂, natAddAnalyticAt π₁ π₂, fun h₁ h₂ => filterUpwardsNormNonneg h₁ ?_⟩
  intro C
  filter_upwards [h₂ C] with m hm x hx j
  exact (norm_le_pi_norm _ j).trans (hm x hx)

theorem compOfEqAnalyticAt : UnlikelyIntersections.F.SequenceOfBlowupsCondition_3 := by
  intro N ℓ S π' π Φ f ⟨R, hR, hR0Impl, isLtInProof_6⟩ ⟨hΦ, γ, hγ, hdiscInProof_2⟩
  refine ⟨fun w => Φ (argInProof_7 R w), ?_, γ, hγ, ?_⟩
  · exact hΦ.comp_of_eq (analyticAtInProof_48 hR) (argInProof_9 hR0Impl)
  · filter_upwards [hdiscInProof_2, isLtInProof_6] with m hm hMultiplicityEqBy x hx
    filter_upwards [hm x hx] with y hy
    rw [hy, argIdentity_2 hMultiplicityEqBy y]

theorem hAAnalyticAt : UnlikelyIntersections.F.TendstoFilterCondition_14 := by
  intro N ℓ T hT S s π' π A P ⟨hsN, hAdm, hP⟩ ⟨R, hR, hR0Impl, isLtInProof_6⟩ hA'
  have hAnalyticAtIdentity_3 : ∀ᶠ z in 𝓝 (0 : (Fin π'.r → ℂ) × (Fin π'.p → ℂ)), AnalyticAt ℂ R z :=
    hR.eventually_analyticAt
  obtain ⟨ε, hε, hValueNonneg_84⟩ := Metric.eventually_nhds_iff_ball.1 hAnalyticAtIdentity_3
  have finsuppSingle_53 : subringInProof_3 S (fun m x => AnalyticAt ℂ R (π'.lam m, π'.isUnitIffEval m x.2)) := by
    filter_upwards [lamStrictBound_4 π' hε, subringGtNorm_2 hT hA' hε] with m h1 h2 x hx
    apply hValueNonneg_84
    rw [mem_ball_zero_iff]
    simp only [Prod.norm_mk]
    exact max_lt h1 (h2 x hx)
  have hgt : Tendsto (argInProof_7 (N := N) R) (𝓝 0) (𝓝 0) := by
    have := (analyticAtInProof_48 (N := N) (w := 0) hR).continuousAt.tendsto
    rwa [argInProof_9 hR0Impl] at this
  refine ⟨fun j w => P j (argInProof_7 R w), ⟨hsN, hA', fun j => ?_⟩, ?_⟩
  · obtain ⟨hPa, integralNormalizationInProof, hnd, hArg_20⟩ := hP j
    refine ⟨hPa.comp_of_eq (analyticAtInProof_48 hR) (argInProof_9 hR0Impl),
      ?_, ?_, ?_⟩
    · exact (hgt.eventually integralNormalizationInProof).mono fun w hw => hw
    · have hfunImpl : (fun u : ℂ => P j (argInProof_7 R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (argInProof N j)))) = fun u : ℂ => P j (0, 0, u • A.symm (argInProof N j)) :=
        funext fun u => by rw [argInProof_10 hR0Impl]
      show ¬ ((fun u : ℂ => P j (argInProof_7 R ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ),
          u • A.symm (argInProof N j)))) =ᶠ[𝓝 0] fun _ => 0)
      rw [hfunImpl]; exact hnd
    · filter_upwards [hArg_20, isLtInProof_6, finsuppSingle_53] with m hm hMultiplicityEqBy hmAImpl x hx
      obtain ⟨hz, hNeInProof⟩ := hm x hx
      have hargImpl := argIdentity_2 (N := N) hMultiplicityEqBy x
      refine ⟨by show P j (argInProof_7 R (π'.arg m x)) = 0; rw [hargImpl]; exact hz, ?_⟩
      have hNatDegreeLeN : DifferentiableAt ℂ (P j) (argInProof_7 R (π'.arg m x)) := by
        rw [hargImpl]
        by_contra hd
        exact hNeInProof (by rw [fderiv_zero_of_not_differentiableAt hd]; rfl)
      have hgd : DifferentiableAt ℂ (argInProof_7 (N := N) R) (π'.arg m x) :=
        (analyticAtInProof_48 (hmAImpl x hx)).differentiableAt
      have hd : DifferentiableAt ℂ (fun w => P j (argInProof_7 R w)) (π'.arg m x) := hNatDegreeLeN.comp _ hgd
      rw [fderivEqDeriv_5 hd]
      have hl : (fun u : ℂ => P j (argInProof_7 R (π'.arg m x + u •
          ((0 : Fin π'.r → ℂ), (0 : Fin π'.p → ℂ), A.symm (argInProof N j))))) =
          fun u : ℂ => P j (π.arg m x + u • ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ),
            A.symm (argInProof N j))) :=
        funext fun u => by rw [argInProof_11, hargImpl]
      rw [hl, ← fderivEqDeriv_5 (by rw [← hargImpl]; exact hNatDegreeLeN)]
      exact hNeInProof
  · filter_upwards [isLtInProof_6] with m hMultiplicityEqBy
    ext y
    simp only [ZsImpl, Set.mem_ofPred_eq]
    exact forall_congr' fun j => by rw [argIdentity_2 hMultiplicityEqBy y]

theorem natAddLamIdentity : UnlikelyIntersections.F.SequenceOfBlowupsTendstoCondition := by
  intro N ℓ T S π k μ hμ
  let π₂ : IdealIndRenameBindData ℓ := ⟨k, 0, μ, fun _ => Fin.elim0, fun j => Fin.elim0 j, fun _ j => Fin.elim0 j, hμ⟩
  refine ⟨eNNRealIdentity π π₂, castAddAnalyticAt π π₂, ⟨fun i => Fin.natAdd π.r i, fun m i => lamIdentity_140 π π₂ m i⟩,
    fun h => filterUpwardsNormNonneg h fun C => Eventually.of_forall fun m x _ j => Fin.elim0 j⟩

theorem hcTendstoConstNhds : UnlikelyIntersections.F.TendstoFilterCondition_16 := by
  intro N ℓ T hT S π k c' κ' hc'
  let π₂ : IdealIndRenameBindData ℓ := ⟨0, k, fun _ => 0, c', κ', hc', tendsto_const_nhds⟩
  refine ⟨eNNRealIdentity π π₂, castAddAnalyticAt π π₂,
    ⟨fun i => Fin.natAdd π.p i, fun i => ⟨natAddIdentity_12 π π₂ i, fun m => natAddIdentity_15 π π₂ m i⟩⟩,
    fun h hnew => filterUpwardsNormNonneg h fun C => ?_⟩
  filter_upwards [hnew C] with m hm x hx j
  exact hm x hx j

theorem divNeZeroTendstoPiNhds : UnlikelyIntersections.F.TendstoFilterCondition_17 := by
  intro ℓ π j b hb hbt
  let π₂ : IdealIndRenameBindData ℓ := ⟨1, 1, fun m _ => b m, fun m _ => π.c m j / b m, fun _ => π.κ j,
    fun m _ => div_ne_zero (π.algebraMapDistinct_2 m j) (hb m), tendsto_pi_nhds.2 fun _ => hbt⟩
  exact ⟨eNNRealIdentity π π₂, castAddAnalyticAt π π₂, ⟨Fin.natAdd π.r 0, fun m => lamIdentity_140 π π₂ m 0⟩,
    Fin.natAdd π.p 0, natAddIdentity_12 π π₂ 0, fun m => natAddIdentity_15 π π₂ m 0⟩


theorem lamAppendEqAppend (π : IdealIndRenameBindData ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) filterInProof_5 (𝓝 0)) (m : ℕ) :
    (π.lamAppend b hb hlam).lam m = Fin.append (π.lam m) (b m) := rfl

theorem lamAppendIdentity_3 (π : IdealIndRenameBindData ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (hlam : Tendsto (fun m => Fin.append (π.lam m) (b m)) filterInProof_5 (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : (π.lamAppend b hb hlam).isUnitIffEval m E j = π.isUnitIffEval m E j / b m j := by
  show π.c m j / b m j * eeImpl (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) =
    π.c m j * eeImpl (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) / b m j
  ring

theorem tendstoGtAppend_2 (π : IdealIndRenameBindData ℓ) (b : ℕ → Fin π.p → ℂ) (hbt : Tendsto b filterInProof_5 (𝓝 0)) :
    Tendsto (fun m => Fin.append (π.lam m) (b m)) filterInProof_5 (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  refine Fin.addCases
    (motive := fun j => Tendsto (fun m => Fin.append (π.lam m) (b m) j) filterInProof_5 (𝓝 0))
    (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; exact tendsto_pi_nhds.1 π.tendstoGtLam_3 i
  · simp only [Fin.append_right]; exact tendsto_pi_nhds.1 hbt i

def castAddNatAdd_2 (r p : ℕ) (w : (Fin (r + p) → ℂ) × (Fin p → ℂ)) : (Fin r → ℂ) × (Fin p → ℂ) :=
  (fun i => w.1 (Fin.castAdd p i), fun j => w.1 (Fin.natAdd r j) * w.2 j)

theorem analyticAtInProof_47 (r p : ℕ) : AnalyticAt ℂ (castAddNatAdd_2 r p) 0 := by
  have h1 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun i : Fin r => w.1 (Fin.castAdd p i)) 0 :=
    analyticAtInProof_39 _ (fun _ _ => rfl) (fun _ _ => rfl) 0
  have h2 : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) =>
      fun j : Fin p => w.1 (Fin.natAdd r j) * w.2 j) 0 := by
    refine analyticAt_pi_iff.2 fun j => ?_
    have ha : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.1 (Fin.natAdd r j)) 0 :=
      analyticAtInProof_39 _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    have hc : AnalyticAt ℂ (fun w : (Fin (r + p) → ℂ) × (Fin p → ℂ) => w.2 j) 0 :=
      analyticAtInProof_39 _ (fun _ _ => rfl) (fun _ _ => rfl) 0
    exact ha.mul hc
  exact h1.prod h2

theorem valueEqZero_989 (r p : ℕ) : castAddNatAdd_2 r p 0 = 0 := by
  ext i <;> simp [castAddNatAdd_2]

theorem analyticAtEventually : UnlikelyIntersections.F.TendstoFilterCondition_13 := by
  intro N ℓ T hT S π b hb hbt hbT
  have hlam := tendstoGtAppend_2 π b hbt
  refine ⟨hlam, ⟨castAddNatAdd_2 π.r π.p, analyticAtInProof_47 π.r π.p, valueEqZero_989 π.r π.p,
    Eventually.of_forall fun m E => ?_⟩, fun hA C => ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · show π.lam m i = (π.lamAppend b hb hlam).lam m (Fin.castAdd π.p i)
      rw [lamAppendEqAppend, Fin.append_left]
    · show π.isUnitIffEval m E j = (π.lamAppend b hb hlam).lam m (Fin.natAdd π.r j) * (π.lamAppend b hb hlam).isUnitIffEval m E j
      rw [lamAppendEqAppend, Fin.append_right, lamAppendIdentity_3, mul_div_assoc']
      exact (mul_div_cancel_left₀ _ (hb m j)).symm
  · filter_upwards [hA (C + 1), hbT, hT.eventually_gt_atTop 0] with m hm hmb hTm x hx
    have h0 : 0 ≤ T m ^ (-C) := (Real.rpow_pos_of_pos hTm _).le
    have hsplit : T m ^ (-C) = T m ^ (-(C + 1)) * T m := by
      rw [← Real.rpow_add_one hTm.ne']; ring_nf
    refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
    rw [show (π.lamAppend b hb hlam).isUnitIffEval m x.2 j = π.isUnitIffEval m x.2 j / b m j from lamAppendIdentity_3 π b hb hlam m x.2 j,
      div_eq_mul_inv, norm_mul, hsplit]
    exact mul_le_mul ((norm_le_pi_norm _ j).trans (hm x hx)) (hmb j) (norm_nonneg _)
      (Real.rpow_pos_of_pos hTm _).le

end

open Filter Topology

namespace FderivZeroOfNotDifferentiableAtTheory_3

theorem isAlgebraicGt {α : Type} [DecidableEq α] (s : Finset α) (c : Finset (Finset α))
    (hc : ∀ x ∈ s, ∃ B ∈ c, x ∈ B) (hs : s.Nonempty) :
    ∃ B ∈ c, s.card ≤ c.card * (s ∩ B).card := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨constantZeroImpl, hB0, -⟩ := hc x hx
  obtain ⟨B, hB, hmax⟩ := c.exists_max_image (fun B => (s ∩ B).card) ⟨constantZeroImpl, hB0⟩
  refine ⟨B, hB, ?_⟩
  have h1 : s ⊆ c.biUnion (fun B => s ∩ B) := by
    intro y hy
    obtain ⟨B', hB', hMemSingletonIdentity⟩ := hc y hy
    exact Finset.mem_biUnion.2 ⟨B', hB', Finset.mem_inter.2 ⟨hy, hMemSingletonIdentity⟩⟩
  calc s.card ≤ (c.biUnion (fun B => s ∩ B)).card := Finset.card_le_card h1
    _ ≤ ∑ B' ∈ c, (s ∩ B').card := Finset.card_biUnion_le
    _ ≤ ∑ _B' ∈ c, (s ∩ B).card := Finset.sum_le_sum fun B' hB' => hmax B' hB'
    _ = c.card * (s ∩ B).card := by rw [Finset.sum_const, smul_eq_mul]

theorem powLeA_5 {t η a n : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hn : n ≤ t ^ (η / 2))
    (h : t ^ η ≤ n * a) : t ^ (η / 2) ≤ a := by
  have hp : 0 < t ^ (η / 2) := Real.rpow_pos_of_pos ht _
  have he : t ^ η = t ^ (η / 2) * t ^ (η / 2) := by rw [← Real.rpow_add ht, add_halves]
  have h2 : t ^ (η / 2) * t ^ (η / 2) ≤ t ^ (η / 2) * a :=
    calc t ^ (η / 2) * t ^ (η / 2) = t ^ η := he.symm
      _ ≤ n * a := h
      _ ≤ t ^ (η / 2) * a := mul_le_mul_of_nonneg_right hn ha
  exact le_of_mul_le_mul_left h2 hp

theorem cardPosRpowPosOfPos {α : Type} {s : Finset α} {t η : ℝ} (ht : 0 < t)
    (h : t ^ η ≤ (s.card : ℝ)) : s.Nonempty := by
  rw [← Finset.card_pos]
  exact_mod_cast (Real.rpow_pos_of_pos ht η).trans_le h

end FderivZeroOfNotDifferentiableAtTheory_3

theorem tendstoFilter_3 : UnlikelyIntersections.F.TendstoFilterCondition_5 := by
  classical
  intro α T hT S ι hι F hS hcov
  obtain ⟨η, hη, hMulEqBy_31⟩ := hS
  have hpowImpl : Tendsto (fun m => T m ^ (η / 2)) filterInProof_5 atTop :=
    (tendsto_rpow_atTop (half_pos hη)).comp hT
  have logHeightLeFinrank : ∀ᶠ m in filterInProof_5, ∃ i, T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, hpowImpl.eventually_ge_atTop (Fintype.card ι : ℝ),
      hMulEqBy_31, hcov] with m hm hn hValuationIdentity_2 hcmImpl
    have hNeInProof : (S m).Nonempty := FderivZeroOfNotDifferentiableAtTheory_3.cardPosRpowPosOfPos hm hValuationIdentity_2
    obtain ⟨B, hB, hc⟩ := FderivZeroOfNotDifferentiableAtTheory_3.isAlgebraicGt (S m) (Finset.univ.image fun i => F i m)
      (fun x hx => by
        obtain ⟨i, hi⟩ := hcmImpl x hx
        exact ⟨F i m, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩) hNeInProof
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
    refine ⟨i, FderivZeroOfNotDifferentiableAtTheory_3.powLeA_5 hm (Nat.cast_nonneg _) hn ?_⟩
    have hcard : (Finset.univ.image fun i => F i m).card ≤ Fintype.card ι :=
      Finset.card_image_le.trans_eq Finset.card_univ
    calc T m ^ η ≤ ((S m).card : ℝ) := hValuationIdentity_2
      _ ≤ ((Fintype.card ι * (S m ∩ F i m).card : ℕ) : ℝ) := by
          exact_mod_cast hc.trans (Nat.mul_le_mul_right _ hcard)
      _ = (Fintype.card ι : ℝ) * ((S m ∩ F i m).card : ℝ) := by push_cast; ring
  have h1 : (⋃ i ∈ (Set.univ : Set ι), {m | T m ^ (η / 2) ≤ ((S m ∩ F i m).card : ℝ)}) ∈
      (Filter.hyperfilter ℕ : Filter ℕ) := by
    refine Filter.mem_of_superset logHeightLeFinrank ?_
    intro m hm
    obtain ⟨i, hi⟩ := hm
    exact Set.mem_biUnion (Set.mem_univ i) hi
  obtain ⟨i, -, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).1 h1
  exact ⟨i, fun m => S m ∩ F i m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, hi⟩, fun m => Finset.inter_subset_right⟩

theorem cardInProof_39 : UnlikelyIntersections.F.TendstoFilterCondition_11 := by
  classical
  intro α T hT S η hη hS evalEqFderiv hcov
  have hex : ∀ m, ∃ B : Finset α, (∀ x ∈ S m, ∃ B' ∈ evalEqFderiv m, x ∈ B') → (S m).Nonempty →
      B ∈ evalEqFderiv m ∧ (S m).card ≤ (evalEqFderiv m).card * (S m ∩ B).card := by
    intro m
    by_cases h1 : ∀ x ∈ S m, ∃ B' ∈ evalEqFderiv m, x ∈ B'
    · by_cases h2 : (S m).Nonempty
      · obtain ⟨B, hB, hc⟩ := FderivZeroOfNotDifferentiableAtTheory_3.isAlgebraicGt (S m) (evalEqFderiv m) h1 h2
        exact ⟨B, fun _ _ => ⟨hB, hc⟩⟩
      · exact ⟨∅, fun _ h => absurd h h2⟩
    · exact ⟨∅, fun h => absurd h h1⟩
  choose FInProof hBf using hex
  have key : ∀ᶠ m in filterInProof_5, FInProof m ∈ evalEqFderiv m ∧ T m ^ (η / 2) ≤ ((S m ∩ FInProof m).card : ℝ) := by
    filter_upwards [hT.eventually_gt_atTop 0, hS, hcov] with m hm hValuationIdentity_2 hcmImpl
    obtain ⟨hB, hc⟩ := hBf m hcmImpl.2 (FderivZeroOfNotDifferentiableAtTheory_3.cardPosRpowPosOfPos hm hValuationIdentity_2)
    refine ⟨hB, FderivZeroOfNotDifferentiableAtTheory_3.powLeA_5 hm (Nat.cast_nonneg _) hcmImpl.1 ?_⟩
    calc T m ^ η ≤ ((S m).card : ℝ) := hValuationIdentity_2
      _ ≤ (((evalEqFderiv m).card * (S m ∩ FInProof m).card : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ((evalEqFderiv m).card : ℝ) * ((S m ∩ FInProof m).card : ℝ) := by push_cast; ring
  exact ⟨fun m => S m ∩ FInProof m, fun m => Finset.inter_subset_left,
    ⟨η / 2, half_pos hη, key.mono fun m hm => hm.2⟩,
    key.mono fun m hm => ⟨FInProof m, hm.1, Finset.inter_subset_right⟩⟩

end UnlikelyIntersections.F.FderivZeroOfNotDifferentiableAtTheory
