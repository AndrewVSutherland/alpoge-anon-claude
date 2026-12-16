import P.MilnorWoodMethod.RotationNumberBounds.LevelBoundValuationIdentityOrderData

noncomputable section

open Set Filter Topology Metric Complex

namespace Arithmetic.MilnorWood.CoeffCondition
open Hyperbolic (Space)
open CoversAndRothBounds

variable {n : ℕ}

private def spaceInProof_25 (S : Fin n → Prop) [DecidablePred S] (w : Space n) : Space n :=
  fun i => if S i then exp (w i) else w i

private def spaceInProof_6 (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) (w : Space n) : Space n :=
  fun i => if S i then w i + 2 * Real.pi * I * k i else w i

private lemma spaceIdentity_19 (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) (w : Space n) :
    spaceInProof_25 S (spaceInProof_6 S k w) = spaceInProof_25 S w := by
  funext i
  by_cases h : S i
  · simp only [spaceInProof_25, spaceInProof_6, h, ↓reduceIte]
    rw [Complex.exp_add, show 2 * (Real.pi : ℂ) * I * (k i : ℂ) = (k i : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · simp [spaceInProof_25, spaceInProof_6, h]

private lemma continuousSpace (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) :
    Continuous (spaceInProof_6 S k) := by
  refine continuous_pi fun i => ?_
  by_cases h : S i
  · simp only [spaceInProof_6, h, ↓reduceIte]; fun_prop
  · simp only [spaceInProof_6, h, ↓reduceIte]; fun_prop

private lemma analyticAtGtSpace (S : Fin n → Prop) [DecidablePred S] (w v : Space n) :
    AnalyticAt ℂ (fun s : ℂ => spaceInProof_25 S (w + s • v)) 0 := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  by_cases h : S i
  · simp only [spaceInProof_25, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · simp only [spaceInProof_25, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

private lemma analyticOnNhdSpace (S : Fin n → Prop) [DecidablePred S] :
    AnalyticOnNhd ℂ (spaceInProof_25 S) univ := by
  intro x _
  refine analyticAt_pi_iff.mpr fun i => ?_
  have hp : AnalyticAt ℂ (fun w : Space n => w i) x := (ContinuousLinearMap.proj (R := ℂ) i).analyticAt x
  by_cases h : S i
  · simp only [spaceInProof_25, h, ↓reduceIte]
    exact analyticAt_cexp.comp hp
  · simp only [spaceInProof_25, h, ↓reduceIte]
    exact hp

private lemma convexSpace (S : Fin n → Prop) [DecidablePred S] (isOfFinOrderInProof_8 : Space n) (ρ : ℝ)
    (h : ∀ i, S i → isOfFinOrderInProof_8 i = 0) : Convex ℝ (spaceInProof_25 S ⁻¹' ball isOfFinOrderInProof_8 ρ) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ball_eq_empty.mpr hρ, preimage_empty]; exact convex_empty
  intro x hx y hy a b ha hb hab
  simp only [mem_preimage, mem_ball, dist_pi_lt_iff hρ] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  by_cases hS : S i
  · simp only [spaceInProof_25, hS, ↓reduceIte, h i hS, dist_zero_right, Complex.norm_exp, Pi.add_apply, Pi.smul_apply,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at hxi hyi ⊢
    rw [← Real.lt_log_iff_exp_lt hρ] at hxi hyi ⊢
    calc a * (x i).re + b * (y i).re < a * Real.log ρ + b * Real.log ρ := by
          rcases ha.lt_or_eq with ha' | ha'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi ha')
              (mul_le_mul_of_nonneg_left hyi.le hb)
          · subst ha'
            have hb' : b = 1 := by linarith
            subst hb'; simpa using hyi
      _ = Real.log ρ := by rw [← add_mul, hab, one_mul]
  · simp only [spaceInProof_25, hS, ↓reduceIte, Pi.add_apply, Pi.smul_apply, dist_eq_norm] at hxi hyi ⊢
    have : a • x i + b • y i - isOfFinOrderInProof_8 i = a • (x i - isOfFinOrderInProof_8 i) + b • (y i - isOfFinOrderInProof_8 i) := by
      conv_lhs => rw [show isOfFinOrderInProof_8 i = a • isOfFinOrderInProof_8 i + b • isOfFinOrderInProof_8 i by rw [← add_smul, hab, one_smul]]
      rw [smul_sub, smul_sub]; abel
    rw [this]
    calc ‖a • (x i - isOfFinOrderInProof_8 i) + b • (y i - isOfFinOrderInProof_8 i)‖ ≤ a * ‖x i - isOfFinOrderInProof_8 i‖ + b * ‖y i - isOfFinOrderInProof_8 i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < ρ := by
          rcases ha.lt_or_eq with ha' | ha'
          · nlinarith [mul_lt_mul_of_pos_left hxi ha', mul_le_mul_of_nonneg_left hyi.le hb]
          · subst ha'
            have hb' : b = 1 := by linarith
            subst hb'; simpa using hyi

private lemma eqOnInProof_5 {X Z G A : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace A] [Group G]
    [MulAction G Z] {π : Z → X} (hπ : Order.MatrixSquareAlternatingBlockData G π univ) {s : Set A} (hs : IsPreconnected s) {f g : A → Z}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hfg : ∀ a ∈ s, π (f a) = π (g a)) {a₀ : A} (ha₀ : a₀ ∈ s)
    (he : f a₀ = g a₀) : EqOn f g s := by
  have hcov : IsCoveringMap π := fun x => hπ.covering x (mem_univ x)
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have := hcov.eq_of_comp_eq (g₁ := s.domRestrict f) (g₂ := s.domRestrict g) hf.domRestrict hg.domRestrict
    (funext fun a => hfg a a.2) ⟨a₀, ha₀⟩ he
  intro a ha
  exact congrFun this ⟨a, ha⟩

private lemma analyticAtNeAnalyticOrderNatAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), f s = s ^ analyticOrderNatAt f 0 * u s := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro ht
    rw [analyticOrderAt_eq_top] at ht
    have := (h.and (nhdsWithin_le_nhds ht)).exists
    obtain ⟨s, hs, hs'⟩ := this
    exact hs hs'
  obtain ⟨u, hu, hu0, hfu⟩ := (hf.analyticOrderAt_eq_natCast).1 (Nat.cast_analyticOrderNatAt htop).symm
  exact ⟨u, hu, hu0, hfu.mono fun s hs => by simpa [smul_eq_mul] using hs⟩

private lemma spaceIdentity_14 (S : Fin n → Prop) [DecidablePred S] (ζ : ℂ → Space n) (hζ : AnalyticAt ℂ ζ 0)
    (hS : ∀ i, S i → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s i ≠ 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w : ℝ → Space n, Continuous w ∧
      (∀ θ, spaceInProof_25 S (w θ) = ζ (circleMap 0 r θ)) ∧
        w (2 * Real.pi) = spaceInProof_6 S (fun i => analyticOrderNatAt (fun s => ζ s i) 0) (w 0) := by
  set k : Fin n → ℕ := fun i => analyticOrderNatAt (fun s => ζ s i) 0 with hk
  have hCircleIdentity : ∀ i, AnalyticAt ℂ (fun s => ζ s i) 0 := analyticAt_pi_iff.1 hζ
  have hex : ∀ i, ∃ u : ℂ → ℂ, S i → AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), ζ s i = s ^ k i * u s := by
    intro i
    by_cases hi : S i
    · obtain ⟨u, h1, h2, h3⟩ := analyticAtNeAnalyticOrderNatAt (hCircleIdentity i) (hS i hi)
      exact ⟨u, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 1, fun h => absurd h hi⟩
  choose u hu using hex
  have valuationAlgebraMap_5 : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt ζ s ∧ ∀ i, S i →
      (ζ s i = s ^ k i * u i s ∧ ContinuousAt (u i) s ∧ u i s / u i 0 ∈ slitPlane) := by
    refine (hζ.eventually_analyticAt.mono fun s hs => hs.continuousAt).and ?_
    rw [eventually_all]
    intro i
    by_cases hi : S i
    · obtain ⟨h1, h2, h3⟩ := hu i hi
      have hConjEqOfRealMemSlitPlane : ∀ᶠ s in 𝓝 (0 : ℂ), u i s / u i 0 ∈ slitPlane := by
        have ht : Tendsto (fun s => u i s / u i 0) (𝓝 0) (𝓝 (u i 0 / u i 0)) :=
          h1.continuousAt.tendsto.div_const _
        rw [div_self h2] at ht
        exact ht (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
      filter_upwards [h3, h1.eventually_analyticAt, hConjEqOfRealMemSlitPlane] with s hs1 hs2Impl hEquivIdentity _
      exact ⟨hs1, hs2Impl.continuousAt, hEquivIdentity⟩
    · exact Eventually.of_forall fun s h => absurd h hi
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1 valuationAlgebraMap_5
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr
  have hmem : ∀ θ : ℝ, dist (circleMap 0 r θ) 0 < r₁ := by
    intro θ
    rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  have hptImpl := fun θ => hball (hmem θ)
  refine ⟨fun θ i => if S i then (k i : ℂ) * ((Real.log r : ℂ) + θ * I) +
      (log (u i 0) + log (u i (circleMap 0 r θ) / u i 0)) else ζ (circleMap 0 r θ) i, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    by_cases hi : S i
    · simp only [hi, ↓reduceIte]
      refine continuous_iff_continuousAt.2 fun θ => ?_
      refine (show Continuous fun θ : ℝ => (k i : ℂ) * ((Real.log r : ℂ) + θ * I) by fun_prop).continuousAt.add ?_
      refine continuousAt_const.add (ContinuousAt.clog ?_ ((hptImpl θ).2 i hi).2.2)
      exact (((hptImpl θ).2 i hi).2.1.comp (continuous_circleMap 0 r).continuousAt).div_const _
    · simp only [hi, ↓reduceIte]
      refine continuous_iff_continuousAt.2 fun θ => ?_
      exact (continuous_apply i).continuousAt.comp ((hptImpl θ).1.comp (continuous_circleMap 0 r).continuousAt)
  · intro θ
    funext i
    simp only [spaceInProof_25]
    by_cases hi : S i
    · simp only [hi, ↓reduceIte]
      obtain ⟨h1, -, h3⟩ := (hptImpl θ).2 i hi
      have hu0 : u i 0 ≠ 0 := (hu i hi).2.1
      rw [h1, exp_add, exp_add, exp_log hu0, exp_log (slitPlane_ne_zero h3), exp_nat_mul, exp_add,
        ← ofReal_exp, Real.exp_log hr.1, circleMap, zero_add]
      field_simp
    · simp [hi]
  · funext i
    simp only [spaceInProof_6]
    have hper : circleMap 0 r (2 * Real.pi) = circleMap 0 r 0 := by
      simpa using periodic_circleMap 0 r 0
    by_cases hi : S i
    · simp only [hi, ↓reduceIte, hper]
      push_cast
      ring
    · simp only [hi, ↓reduceIte, hper]

private lemma circleMapInProof_3 {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, p (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  refine hp ?_ (circleMap_ne_center hr.1.ne')
  simpa [abs_of_pos hr.1] using hr.2

theorem hballMetric_4 : ArithmeticCoeffConditionCondition_2 := by
  intro orderInProof_6 orderInProof_5 n X _ U A T θ a hU hT hθ hA isOfFinOrderInProof_8 isPrimitiveRoot_16
  classical
  obtain ⟨baseChangeInProof_6, hr, circleMapInProof_4⟩ := hT
  obtain ⟨ρ₁, hSizeLePow, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds isPrimitiveRoot_16)
  have logHeightLeFinrank : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ < ρ₁ ∧ ∀ i, isOfFinOrderInProof_8 i ≠ 0 → ρ ≤ ‖isOfFinOrderInProof_8 i‖ := by
    have hlt : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ρ₁ := nhdsWithin_le_nhds (eventually_lt_nhds hSizeLePow)
    refine (eventually_mem_nhdsWithin.mono fun ρ (h : 0 < ρ) => h).and (hlt.and ?_)
    exact (eventually_all.2 fun i => by
        by_cases h0 : isOfFinOrderInProof_8 i = 0
        · exact Eventually.of_forall fun _ h => (h h0).elim
        · have hlt' : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ‖isOfFinOrderInProof_8 i‖ := nhdsWithin_le_nhds (eventually_lt_nhds (norm_pos_iff.2 h0))
          exact hlt'.mono fun _ h _ => h.le)
  obtain ⟨ρ, kInProof, algebraMapInProof_148, hNormIdentity_2⟩ := logHeightLeFinrank.exists
  let S : Fin n → Prop := fun i => 0 < a i ∧ isOfFinOrderInProof_8 i = 0
  let E := spaceInProof_25 S
  let O := E ⁻¹' ball isOfFinOrderInProof_8 ρ
  let hh : Space n → ℂ := fun w => MvPolynomial.eval (E w) T.V.Δ
  let P := {w ∈ O | hh w ≠ 0}
  let x : Space n → X := T.ι ∘ E
  have hEcImpl : Continuous E := continuousOn_univ.mp (analyticOnNhdSpace S).continuousOn
  have hAlgebraMapMemO_2 : ∀ w ∈ O, E w ∈ ball T.c (2 * T.r) := fun w hw => hball (ball_subset_ball algebraMapInProof_148.le hw)
  have hAnalyticOrderNatAt_2 : ∀ w ∈ P, E w ∈ T.mvPolynomialEqAdjoin := fun w hw => ⟨hAlgebraMapMemO_2 w hw.1, hw.2⟩
  have hOopen : IsOpen O := isOpen_ball.preimage hEcImpl
  have hConvexEqConvexBall : Convex ℝ O := convexSpace S isOfFinOrderInProof_8 ρ fun _ hi => hi.2
  have hdiff : DifferentiableOn ℂ hh O :=
    (((AnalyticOnNhd.eval_mvPolynomial T.V.Δ).comp (analyticOnNhdSpace S) (mapsTo_univ _ _)).mono
      (subset_univ _)).differentiableOn
  have hxc : ContinuousOn x P := circleMapInProof_4.2.1.comp hEcImpl.continuousOn hAnalyticOrderNatAt_2
  have hLineIdentity : ∀ w ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), hh (w + s • v) ≠ 0) →
      ContinuousOnIccCondition A.G A.π (fun s => x (w + s • v)) (· = 1) := by
    intro w hw v hvImpl
    have hD : AnalyticAtBallCondition T fun s => E (w + s • v) := by
      refine ⟨analyticAtGtSpace S w v, by simpa using hAlgebraMapMemO_2 w hw, ?_⟩
      have hO' : ∀ᶠ s in 𝓝[≠] (0 : ℂ), w + s • v ∈ O := by
        apply nhdsWithin_le_nhds
        have : ContinuousAt (fun s : ℂ => w + s • v) 0 := by fun_prop
        exact this.preimage_mem_nhds (by simpa using hOopen.mem_nhds hw)
      filter_upwards [hvImpl, hO'] with s hs1 hs2Impl
      exact ⟨hAlgebraMapMemO_2 _ hs2Impl, hs1⟩
    obtain ⟨lmulCharpoly_4, hordImpl⟩ := orderInProof_5 n X U T θ a _ hU ⟨baseChangeInProof_6, hr, circleMapInProof_4⟩ hθ hD
    have hzeroImpl : ∀ i, a i * analyticOrderNatAt (fun s : ℂ => E (w + s • v) i) 0 = 0 := by
      intro i
      rcases Nat.eq_zero_or_pos (a i) with ha | ha
      · simp [ha]
      have hNeInProof : E (w + (0 : ℂ) • v) i ≠ 0 := by
        simp only [zero_smul, add_zero, E, spaceInProof_25]
        split_ifs with hS
        · exact exp_ne_zero _
        · have hCircleIdentity : isOfFinOrderInProof_8 i ≠ 0 := fun h => hS ⟨ha, h⟩
          have hd : dist (E w i) (isOfFinOrderInProof_8 i) < ρ := (dist_le_pi_dist _ _ i).trans_lt (mem_ball.mp hw)
          simp only [E, spaceInProof_25, hS, ↓reduceIte] at hd
          intro h0
          rw [h0, dist_zero_left] at hd
          exact absurd (hNormIdentity_2 i hCircleIdentity) (not_le.2 hd)
      have han : AnalyticAt ℂ (fun s : ℂ => E (w + s • v) i) 0 :=
        analyticAt_pi_iff.mp (analyticAtGtSpace S w v) i
      simp [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr hNeInProof]
    have hmono := hA _ _ lmulCharpoly_4 hordImpl
    simp only [hzeroImpl, Nat.cast_zero, Finset.sum_const_zero, neg_zero, iff_true] at hmono
    exact hmono
  obtain ⟨z₀, hz₀⟩ := A.principal.surj (x 0) (mem_univ _)
  obtain ⟨hHliftOrder, hlift⟩ := orderInProof_6 n X A.Z A.G A.π x O hh A.principal hOopen hConvexEqConvexBall hdiff hxc hLineIdentity
  obtain ⟨τ, hCardLeG, -, hKey⟩ := hlift 0 z₀ hz₀
  have hshift : ∀ k : Fin n → ℕ, ∃ g : A.G, ∀ w ∈ P, τ (spaceInProof_6 S k w) = g • τ w := by
    intro k
    by_cases hNeInProof : P.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hNeInProof
      have hmemP : MapsTo (spaceInProof_6 S k) P P := by
        intro w hw
        simpa [P, O, hh, E, spaceIdentity_19] using hw
      obtain ⟨g, hg, -⟩ := A.principal.trans (τ w₀) (τ (spaceInProof_6 S k w₀)) (mem_univ _)
        (by rw [hKey, hKey]; simp [x, E, spaceIdentity_19])
      refine ⟨g, fun w hw => eqOnInProof_5 A.principal hHliftOrder (hCardLeG.comp (continuousSpace S k).continuousOn hmemP)
        ((A.principal.cont g).comp_continuousOn hCardLeG) ?_ hw₀ hg.symm hw⟩
      intro w' _
      simp [hKey, A.principal.inv, x, E, spaceIdentity_19]
    · exact ⟨1, fun w hw => (hNeInProof ⟨w, hw⟩).elim⟩
  choose g hg using hshift
  refine ⟨ρ, kInProof, fun v => g fun i => v i / a i, ?_⟩
  intro ζ hζ hAevalEqSubtype
  obtain ⟨hQQ, -, hAnalyticOrderNatAt_3⟩ := hζ
  have hk : spaceInProof_6 S (fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) =
      spaceInProof_6 S fun i => analyticOrderNatAt (fun s => ζ s i) 0 := by
    funext w i
    by_cases hS : S i
    · simp [spaceInProof_6, hS, Nat.mul_div_cancel_left _ hS.1]
    · simp [spaceInProof_6, hS]
  have hS : ∀ i, S i → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s i ≠ 0 := by
    intro i hi
    obtain ⟨C, hC⟩ := hθ
    filter_upwards [hAnalyticOrderNatAt_3] with s hs h0
    have h1 := (hC _ hs).1
    rw [Ne, inv_eq_zero, Finset.prod_eq_zero_iff] at h1
    exact h1 ⟨i, Finset.mem_univ _, by rw [h0, zero_pow hi.1.ne']⟩
  have valuationAlgebraMap_5 : ∀ᶠ s in 𝓝 (0 : ℂ), ζ s ∈ ball isOfFinOrderInProof_8 ρ :=
    hQQ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hAevalEqSubtype)
  unfold TowerConstantsImpl.MonoFamIsClosedIInterData
  filter_upwards [spaceIdentity_14 S ζ hQQ hS, circleMapInProof_3 (hAnalyticOrderNatAt_3.and (nhdsWithin_le_nhds valuationAlgebraMap_5))]
    with r differentiableOnEqExp hr γ naturalInProof_45 hCircleMapIdentity g' hg'
  obtain ⟨w, hwc, hwE, hw2Impl⟩ := differentiableOnEqExp
  have hCircleMapIdentity_5 : ∀ θ, E (w θ) = ζ (circleMap 0 r θ) := hwE
  have hwP : ∀ θ, w θ ∈ P := fun θ => ⟨by simpa [O, hCircleMapIdentity_5] using (hr θ).2, by simpa [hh, hCircleMapIdentity_5] using (hr θ).1.2⟩
  have hQuotientEqCircleMap : ContinuousOn (fun θ => τ (w θ)) (Icc 0 (2 * Real.pi)) :=
    hCardLeG.comp hwc.continuousOn fun θ _ => hwP θ
  have hCircleMapIdentity_7 : ∀ θ, A.π (τ (w θ)) = T.ι (ζ (circleMap 0 r θ)) := fun θ => by simp [hKey, x, hCircleMapIdentity_5]
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := left_mem_Icc.2 (by positivity)
  obtain ⟨h₀, hh₀, -⟩ := A.principal.trans (τ (w 0)) (γ 0) (mem_univ _) (by rw [hCircleMapIdentity 0 h0, hCircleMapIdentity_7]; rfl)
  have heq := eqOnInProof_5 A.principal isPreconnected_Icc naturalInProof_45 ((A.principal.cont h₀).comp_continuousOn hQuotientEqCircleMap)
    (fun θ hθ => by
      show A.π (γ θ) = A.π (h₀ • τ (w θ))
      rw [A.principal.inv, hCircleMapIdentity θ hθ, hCircleMapIdentity_7]; rfl) h0 hh₀.symm
    (right_mem_Icc.2 (by positivity))
  have hend : τ (w (2 * Real.pi)) = g (fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) • τ (w 0) := by
    rw [hw2Impl, ← hk]
    exact hg _ _ (hwP 0)
  rw [isConj_iff]
  refine ⟨h₀, ?_⟩
  have h1 : (h₀ * g fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) • τ (w 0) = (g' * h₀) • τ (w 0) := by
    rw [mul_smul, mul_smul, ← hend, hh₀, ← hg', heq]
    rfl
  have h2 := (A.principal.trans (τ (w 0)) ((g' * h₀) • τ (w 0)) (mem_univ _) (A.principal.inv _ _)).unique h1 rfl
  rw [h2, mul_inv_cancel_right]

end Arithmetic.MilnorWood.CoeffCondition
