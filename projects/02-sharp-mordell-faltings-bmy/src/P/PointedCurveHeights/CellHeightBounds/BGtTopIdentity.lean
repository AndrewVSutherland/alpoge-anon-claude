import P.PointedCurveHeights.CellHeightBounds.MaximalCells

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
open Hyperbolic (Space)

private lemma aEqZero_53 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (h : LogCondition_2 σ φ a)
    (hb : ∃ C, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ s)| ≤ C) : a = 0 := by
  by_contra ha
  obtain ⟨c, hc⟩ := h
  obtain ⟨C, hC⟩ := hb
  have differentiableOnEqExp : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] 0) atBot := by
    simp_rw [Real.log_pow]
    exact ((Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot (by norm_num))
  have habs : Tendsto (fun s : ℂ => |a| * |Real.log (‖s‖ ^ 2)|) (𝓝[≠] 0) atTop :=
    (tendsto_abs_atBot_atTop.comp differentiableOnEqExp).const_mul_atTop (abs_pos.2 ha)
  obtain ⟨s, hs1, hs2Impl, hEquivIdentity⟩ := (hc.and (hC.and (habs.eventually_gt_atTop (c + C)))).exists
  have : |a * Real.log (‖s‖ ^ 2)| ≤ c + C := by
    calc |a * Real.log (‖s‖ ^ 2)| = |φ (σ s) - (φ (σ s) - a * Real.log (‖s‖ ^ 2))| := by ring_nf
      _ ≤ |φ (σ s)| + |φ (σ s) - a * Real.log (‖s‖ ^ 2)| := abs_sub _ _
      _ ≤ c + C := by linarith
  rw [abs_mul] at this
  linarith

variable {X : Type} [TopologicalSpace X]

private lemma existsHcontMetric (A : TowerConstantsImpl X) {τ : ℂ → X} {P : A.G → Prop}
    (hτ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt τ s) (h : A.MonoFamIsClosedIInterData τ P) : ∃ g, P g := by
  obtain ⟨ε, hε, hcont⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hτ)
  have finsuppSingle_53 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε ∧ 0 < r :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε)).and self_mem_nhdsWithin
  obtain ⟨r, hr, hrε, hr0⟩ := (h.and finsuppSingle_53).exists
  have encardEuclideanGeometry : ∀ t : ℝ, ContinuousAt τ (circleMap 0 r t) := fun t => hcont
    (by rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr0]; exact hrε)
    (by rw [mem_compl_singleton_iff, ← norm_ne_zero_iff, norm_circleMap_zero]; exact (abs_pos.2 hr0.ne').ne')
  let L : C(unitInterval, X) := ⟨fun t => τ (circleMap 0 r (2 * Real.pi * t)), continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := τ ∘ circleMap 0 r) ((encardEuclideanGeometry _).comp (continuous_circleMap 0 r).continuousAt)
      (continuous_const.mul continuous_subtype_val).continuousAt⟩
  have evalEqFderiv : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.2 A.principal.covering
  obtain ⟨z, hz⟩ := A.principal.surj (L 0) trivial
  obtain ⟨Γ, hΓ, -⟩ := evalEqFderiv.exists_path_lifts L z hz.symm
  let γ : ℝ → A.Z := fun θ => Γ (projIcc 0 1 zero_le_one (θ / (2 * Real.pi)))
  have hγ : Continuous γ := Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const _))
  have hCircleMapIdentity : ∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = τ (circleMap 0 r θ) := by
    intro θ hθ
    have hmem : θ / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg hθ.1 (by positivity)
      · rw [div_le_one (by positivity)]; exact hθ.2
    have := congrFun hΓ (projIcc 0 1 zero_le_one (θ / (2 * Real.pi)))
    simp only [Function.comp, L, ContinuousMap.coe_mk, projIcc_of_mem _ hmem] at this
    rw [mul_div_cancel₀ _ (by positivity)] at this
    simp only [γ, projIcc_of_mem _ hmem]
    exact this
  have shrinkInProof : A.π (γ (2 * Real.pi)) = A.π (γ 0) := by
    rw [hCircleMapIdentity _ ⟨by positivity, le_rfl⟩, hCircleMapIdentity _ ⟨le_rfl, by positivity⟩, ← zero_add (2 * Real.pi),
      periodic_circleMap]
  obtain ⟨g, hg, -⟩ := A.principal.trans (γ 0) (γ (2 * Real.pi)) trivial shrinkInProof
  exact ⟨g, hr γ hγ.continuousOn hCircleMapIdentity g hg.symm⟩

private lemma mEqZero_11 (A : TowerConstantsImpl X) {m : ℝ} (h : A.TowerConstantsCondition_2 m 1) : m = 0 := by
  obtain ⟨l, hl, b, hb⟩ := h
  have := hb A.t₀
  simp only [one_pow, one_smul, left_eq_add, mul_eq_zero, Nat.cast_eq_zero] at this
  exact this.resolve_left (by omega)

variable {Y : Type} [TopologicalSpace Y]

private lemma hcontHmaps {C : SpaceMvPolynomialIsCoveringMapOnData Y 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y}
    {r : ℝ} (hE : C.MvPolynomialEvalCondition_7 β e σ r) (i : Fin k) : C.PowerSeriesCoeffCondition (σ i) := by
  obtain ⟨hr, -, shrinkInProof, -⟩ := hE
  obtain ⟨he, -, hcont, hmaps⟩ := shrinkInProof i
  have hopen : IsOpen (arithmeticInProof_5 (e i) r) :=
    isOpen_compl_singleton.inter (isOpen_lt (continuous_norm.pow (e i)) continuous_const)
  have valuationAlgebraMap_5 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ arithmeticInProof_5 (e i) r := by
    have h0 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e i < r := by
      have : Continuous fun s : ℂ => ‖s‖ ^ e i := by fun_prop
      exact this.continuousAt.eventually_lt continuousAt_const (by simp [zero_pow he.ne', hr])
    exact (eventually_nhdsWithin_of_eventually_nhds h0).and self_mem_nhdsWithin |>.mono
      fun s hs => ⟨hs.2, hs.1⟩
  refine ⟨valuationAlgebraMap_5.mono fun s hs => ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmaps s hs).1⟩, fun j => ?_⟩
  have hMeromorphicAtGt : MeromorphicAt (elimInProof_11 (β i) (e i)) 0 := by
    cases β i with
    | none => exact ((analyticAt_id.pow _).meromorphicAt).inv
    | some b => exact (analyticAt_const.add (analyticAt_id.pow _)).meromorphicAt
  refine hMeromorphicAtGt.congr (valuationAlgebraMap_5.mono fun s hs => ?_)
  rw [Subsingleton.elim j 0]
  exact (hmaps s hs).2.symm

private lemma inrIff_2 {C : SpaceMvPolynomialIsCoveringMapOnData Y 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y}
    {r ρ : ℝ} (hE : C.MvPolynomialEvalCondition_7 β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) {x : Y} (hx : x ∈ C.Ω)
    (hfarImpl : ρ⁻¹ < ‖C.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < ρ) :
    ∃ i s, s ∈ arithmeticInProof_5 (e i) r ∧ ‖s‖ ^ e i < ρ ∧ σ i s = x := by
  obtain ⟨hr, hroots, shrinkInProof, hcover⟩ := hE
  have hIsLocalizationEqMvPolynomial : r⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ hρr
  obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := hcover x hx (hfarImpl.imp (fun h => hIsLocalizationEqMvPolynomial.trans_lt h)
    fun ⟨b, hb, h⟩ => ⟨b, hb, h.trans_le hρr⟩)
  dsimp only at hs hσ
  refine ⟨i, s, hs, ?_, hσ⟩
  obtain ⟨-, hβ, -, hmaps⟩ := shrinkInProof i
  have hp : C.p x 0 = elimInProof_11 (β i) (e i) s := hσ ▸ (hmaps s hs).2
  have hs0 : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have hsr : ‖s‖ ^ e i < r := hs.2
  cases hbiImpl : β i with
  | none =>
    simp only [hbiImpl, elimInProof_11, Option.elim] at hp
    have hnorm : ‖C.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hp, norm_inv, norm_pow]
    rcases hfarImpl with h | ⟨b, hb, h⟩
    · rw [hnorm] at h
      exact (inv_lt_inv₀ hρ hs0).1 h
    · exfalso
      have h1 := norm_sub_norm_le (C.p x 0) b
      have h2 := (hroots b hb).1
      have h3 : r⁻¹ < (‖s‖ ^ e i)⁻¹ := (inv_lt_inv₀ hr hs0).2 hsr
      rw [hnorm] at h1
      linarith
  | some bi =>
    simp only [hbiImpl, elimInProof_11, Option.elim] at hp
    have oneLeExpExp := hβ bi hbiImpl
    have hd : ‖C.p x 0 - bi‖ = ‖s‖ ^ e i := by rw [hp, add_sub_cancel_left, norm_pow]
    rcases hfarImpl with h | ⟨b, hb, h⟩
    · exfalso
      have h1 := norm_sub_norm_le (C.p x 0) bi
      have h2 := (hroots bi oneLeExpExp).1
      linarith
    · by_cases hbbImpl : b = bi
      · subst hbbImpl
        rw [← hd]
        exact h
      · exfalso
        have h1 := (hroots bi oneLeExpExp).2 b hb hbbImpl
        have h2 : ‖b - bi‖ ≤ ‖C.p x 0 - bi‖ + ‖C.p x 0 - b‖ := by
          calc ‖b - bi‖ = ‖(C.p x 0 - bi) - (C.p x 0 - b)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        linarith

private lemma mBound_39 {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData Y n} (hS : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) {F : Y → ℝ}
    (hF : ContinuousOn F U.Ω) {K : Set (Space n)} (hK : IsCompact K) (hMvPolynomialNeZero_3 : ∀ ξ ∈ K, MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ M, ∀ x ∈ U.Ω, U.p x ∈ K → |F x| ≤ M := by
  refine hK.induction_on (p := fun S => ∃ M, ∀ x ∈ U.Ω, U.p x ∈ S → |F x| ≤ M) ⟨0, fun _ _ h => h.elim⟩
    (fun s t hst ⟨M, hM⟩ => ⟨M, fun x hx h => hM x hx (hst h)⟩)
    (fun s t ⟨M, hM⟩ ⟨N, hN⟩ => ⟨max M N, fun x hx h => h.elim (fun h => (hM x hx h).trans (le_max_left _ _))
      fun h => (hN x hx h).trans (le_max_right _ _)⟩) fun ξ hξ => ?_
  have hopen : IsOpen {ζ : Space n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen ξ (hMvPolynomialNeZero_3 ξ hξ)
  obtain ⟨-, -, hFderivIdentity_24, -⟩ := hS n Y U hU
  obtain ⟨τ, hτ, hbij⟩ := hFderivIdentity_24 (Metric.ball ξ ε) Metric.isOpen_ball (convex_ball ξ ε) fun ζ hζ => hball hζ
  have hsub : Metric.closedBall ξ (ε / 2) ⊆ Metric.ball ξ ε := Metric.closedBall_subset_ball (by linarith)
  have hbound : ∀ j, ∃ C, ∀ ζ ∈ Metric.closedBall ξ (ε / 2), ‖F (τ j ζ)‖ ≤ C := fun j =>
    (isCompact_closedBall ξ (ε / 2)).exists_bound_of_continuousOn
      ((hF.comp (hτ j).2.1 fun ζ hζ => ((hτ j).2.2 ζ hζ).1).mono hsub)
  choose C hC using hbound
  refine ⟨Metric.ball ξ (ε / 2), nhdsWithin_le_nhds (Metric.ball_mem_nhds ξ (by linarith)), ∑ j, |C j|,
    fun x hx hpx => ?_⟩
  obtain ⟨j, -, hj⟩ := (hbij (U.p x) (hsub (Metric.ball_subset_closedBall hpx))).surjOn ⟨hx, rfl⟩
  dsimp only at hj
  have := hC j (U.p x) (Metric.ball_subset_closedBall hpx)
  rw [hj, Real.norm_eq_abs] at this
  exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ j)))

private lemma normLeM {C : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hS : FderivMvPolynomialCondition) (hC : C.MvPolynomialEvalCondition) {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → Y} {r : ℝ} (hE : C.MvPolynomialEvalCondition_7 β e σ r) {F : Y → ℝ} (hF : ContinuousOn F C.Ω)
    (hend : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |F (σ i s)| ≤ c) : ∃ M, ∀ x ∈ C.Ω, |F x| ≤ M := by
  choose c hc using hend
  obtain ⟨δ, hδ, valuationAlgebraMap_5⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (eventually_all.2 hc))
  set δ' := min δ 1 with hLe_2
  have hValueNonneg_5 : 0 < δ' := lt_min hδ one_pos
  set ρ := min r (δ' ^ ∑ i, e i) with hMaxSqrtEqMax
  have hρ : 0 < ρ := lt_min hE.1 (pow_pos hValueNonneg_5 _)
  have hρr : ρ ≤ r := min_le_left _ _
  let K : Set (Space 1) := {ξ | ‖ξ 0‖ ≤ ρ⁻¹ ∧ ∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ρ ≤ ‖ξ 0 - b‖}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hK' : K = {ξ : Space 1 | ‖ξ 0‖ ≤ ρ⁻¹} ∩
          ⋂ b : ℂ, ⋂ (_ : MvPolynomial.eval (fun _ => b) C.Δ = 0), {ξ : Space 1 | ρ ≤ ‖ξ 0 - b‖} := by
        ext ξ
        simp only [K, mem_inter_iff, mem_iInter]
        rfl
      rw [hK']
      exact (isClosed_le (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
        (isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_le continuous_const
          (continuous_norm.comp ((continuous_apply 0).sub continuous_const)))
    · refine (Metric.isBounded_closedBall (x := (0 : Space 1)) (r := ρ⁻¹)).subset fun ξ hξ => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (inv_nonneg.2 hρ.le)]
      intro j
      rw [Subsingleton.elim j 0]
      exact hξ.1
  have hMvPolynomialNeZero_3 : ∀ ξ ∈ K, MvPolynomial.eval ξ C.Δ ≠ 0 := by
    intro ξ hξ h
    have hAevalIffEval : ξ = fun _ => ξ 0 := funext fun j => by rw [Subsingleton.elim j 0]
    rw [hAevalIffEval] at h
    have := hξ.2 _ h
    simp only [sub_self, norm_zero] at this
    linarith
  obtain ⟨M, hM⟩ := mBound_39 hS hC hF hKc hMvPolynomialNeZero_3
  refine ⟨max M (∑ i, |c i|), fun x hx => ?_⟩
  by_cases hxK : C.p x ∈ K
  · exact (hM x hx hxK).trans (le_max_left _ _)
  · have hfarImpl : ρ⁻¹ < ‖C.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < ρ := by
      simp only [K, mem_ofPred_eq, not_and_or, not_le, not_forall, exists_prop] at hxK
      exact hxK
    obtain ⟨i, s, hs, hSStrictBound_2, rfl⟩ := inrIff_2 hE hρ hρr hx hfarImpl
    have hsδ : ‖s‖ < δ' := by
      by_contra h
      replace h := not_lt.1 h
      have h1 : δ' ^ ∑ j, e j ≤ δ' ^ e i := pow_le_pow_of_le_one hValueNonneg_5.le (min_le_right _ _)
        (Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i))
      have h2 : δ' ^ e i ≤ ‖s‖ ^ e i := pow_le_pow_left₀ hValueNonneg_5.le h _
      have h3 : ρ ≤ δ' ^ ∑ j, e j := min_le_right _ _
      linarith
    have := valuationAlgebraMap_5 (by rw [dist_zero_right]; exact hsδ.trans_le (min_le_left _ _)) hs.1 i
    exact this.trans ((le_abs_self _).trans
      ((Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)).trans (le_max_right _ _)))

theorem bGtTopIdentity : ModelConditionCondition_54 := by
  intro bGt iooNeHasDerivAt n X Y _ _ U V ι A ψ θ hU hV hι hmapImpl hmodImpl hψ hθ hValuePos_26 matrixZMod_46 hdetImpl hAlgebraMapMemV
  obtain ⟨k, β, e, σ, r, hE⟩ := bGt.topIdentity Y V hV
  have hpullImpl := iooNeHasDerivAt n X U hU
  have hV' := hpullImpl.2 1 Y V ι hV hι hmapImpl hmodImpl
  have hContinuousEqBy_7 : ContinuousOn (ψ ∘ ι) V.Ω :=
    ((bGt.detIdentityZeroLeOne 1 Y V hV).2.2.2.2.2.2.2.2 _ (hV'.2.2.2 ψ hψ)).1
  have hend : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |(ψ ∘ ι) (σ i s)| ≤ c := by
    intro i
    have lmulCharpoly_4 := hcontHmaps hE i
    have hHVIdentity_2 : U.PowerSeriesCoeffCondition (ι ∘ σ i) := hV'.1 _ lmulCharpoly_4
    obtain ⟨a, ha⟩ := (hpullImpl.1 _ hHVIdentity_2).2.2 θ hθ
    obtain ⟨b, hb⟩ := (hpullImpl.1 _ hHVIdentity_2).2.2 ψ hψ
    obtain ⟨C₀, hC₀⟩ := hValuePos_26
    obtain ⟨C₁, hC₁⟩ := hAlgebraMapMemV
    have ha0 : a = 0 := by
      refine aEqZero_53 ha ⟨max C₁ C₀, lmulCharpoly_4.1.mono fun s hs => ?_⟩
      have h1 := hC₁ _ hs.2
      have h0 := hC₀ _ (hmapImpl hs.2)
      simp only [Function.comp, Pi.zero_apply, zero_add] at h1 h0 ⊢
      rw [abs_le]
      constructor <;> [linarith [le_max_right C₁ C₀]; linarith [le_max_left C₁ C₀]]
    have hmono := (hdetImpl _ a hHVIdentity_2 ha).and (matrixZMod_46 _ b hHVIdentity_2 hb)
    obtain ⟨g, hg1, hg⟩ := existsHcontMetric A (P := fun g => (g = 1 ↔ a = 0) ∧ A.TowerConstantsCondition_2 (-b) g)
      (hHVIdentity_2.1.mono fun _ h => h.1)
      (hmono.mono fun _ h γ hc hγ g hg => ⟨h.1 γ hc hγ g hg, h.2 γ hc hγ g hg⟩)
    obtain rfl := hg1.2 ha0
    have hb0Impl : b = 0 := by simpa using mEqZero_11 A hg
    subst hb0Impl
    obtain ⟨c, hc⟩ := hb
    exact ⟨c, hc.mono fun s hs => by simpa using hs⟩
  obtain ⟨M, hM⟩ := normLeM bGt.fderivIdentity_2 hV hE hContinuousEqBy_7 hend
  exact ⟨⟨M, fun x hx => by simpa using (abs_le.1 (hM x hx)).2⟩,
    ⟨M, fun x hx => by have := (abs_le.1 (hM x hx)).1; simp only [Pi.zero_apply]; linarith⟩⟩

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
