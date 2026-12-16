import P.MilnorWoodMethod.RootMonodromy.Curves

noncomputable section

open Set Filter Topology Polynomial

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
open RootMonodromy

variable {k D : ℕ}

private lemma evalEqSum_4 (u : ComputableIrreducibleCondition k D) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : CardZModCondition k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [ComputableIrreducibleCondition.F, eval_finsetSum]

private lemma continuousGtEval_2 : Continuous fun w : ComputableIrreducibleCondition k D × ℂ × ℂ => (w.1.F w.2.1).eval w.2.2 := by
  simp only [evalEqSum_4]
  fun_prop

private lemma separableInProof_19 (hp : TopBotFinrankBoundBotData) (hk : 0 < k) (u₀ : ComputableIrreducibleCondition k D) (x δ : ℝ)
    (h : ∀ T : ℂ, |T.re - x| ≤ δ → (u₀.F T).Separable) :
    ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - x| ≤ δ → (u.F T).Separable := by
  obtain ⟨-, hopen, hu⟩ := hp k D hk
  obtain ⟨-, -, ⟨ρ, hρ⟩, -⟩ := hu u₀
  have hK : IsCompact ({T : ℂ | |T.re - x| ≤ δ} ∩ Metric.closedBall 0 ρ) :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (by fun_prop) continuous_const).inter Metric.isClosed_closedBall)
      (Metric.isBounded_closedBall.subset inter_subset_right)
  have valuationAlgebraMap_5 := hK.eventually_forall_of_forall_eventually (x₀ := u₀)
    (P := fun (u : ComputableIrreducibleCondition k D) (T : ℂ) => (u.F T).Separable) fun T hT => hopen.mem_nhds (h T hT.1)
  filter_upwards [hρ, valuationAlgebraMap_5] with u h1 h2 T hT
  by_cases hT' : ρ < ‖T‖
  · exact h1 T hT'
  · exact h2 T ⟨hT, by simpa using not_lt.1 hT'⟩

private lemma oneIdentity_374 (hc : FrameIccCondition) (hk : 0 < k) (S : Frame k D) (u : ComputableIrreducibleCondition k D) (a b h : ℝ)
    (hadm : IntegralIdentityLogCondition u a b h) (hreg : ∀ x ∈ Icc a b, ∀ t, CoeffEvalCondition u x t) : S.M u a b h = 1 := by
  obtain ⟨h₀, hlowImpl, hle⟩ := ((S.low u).and (eventually_le_atBot h)).exists
  have hSeparable_2 : IntegralIdentityLogCondition u a b h₀ := ⟨hadm.1, hadm.2.1, fun x hx => hreg x hx h₀⟩
  rw [(hc k D S u a b h₀ hk hSeparable_2).2.1 h hle fun x hx t _ => hreg x hx t]
  exact hlowImpl a b hSeparable_2

private lemma existsSeparable_3 {u₀ : ComputableIrreducibleCondition k D} {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ}
    (hCutEqMin : SubalgebraEndTopIntIdemData u₀ L a β) {t : ℕ} (ht : t < L) (hsep : (u₀.F (β t)).Separable) :
    ∃ δ > 0, ∀ T : ℂ, |T.re - (β t).re| ≤ δ → (u₀.F T).Separable := by
  obtain ⟨hmono, hinImpl, hspImpl⟩ := hCutEqMin
  obtain ⟨h1, h2⟩ := hinImpl t ht
  refine ⟨min ((β t).re - a t) (a (t + 1) - (β t).re) / 2,
    half_pos (lt_min (by linarith) (by linarith)), fun T hT => ?_⟩
  by_contra hns
  obtain ⟨t', ht', rfl⟩ := hspImpl T (Or.inl hns)
  have hT := abs_le.1 hT
  have hm1 := min_le_left ((β t).re - a t) (a (t + 1) - (β t).re)
  have hm2Impl := min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)
  obtain ⟨h1Impl, h2'⟩ := hinImpl t' ht'
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · have : a (t' + 1) ≤ a t := hmono.monotone (by omega)
    linarith
  · exact hns hsep
  · have : a (t + 1) ≤ a t' := hmono.monotone (by omega)
    linarith

private lemma vIdentity_83 (hvImpl : FrameUnivCondition) (hc : FrameIccCondition) (hk : 0 < k) (S : Frame k D)
    (u₀ : ComputableIrreducibleCondition k D) (z₀ : ℂ × ℂ) (hz₀ : z₀ ∈ u₀.aevalEqAlgebraMap univ) (δ : ℝ) (hδ : 0 < δ)
    (hreg : ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - z₀.1.re| ≤ δ → (u.F T).Separable) :
    ∃ v₀, ∀ᶠ w in 𝓝 (u₀, z₀), w.2 ∈ w.1.aevalEqAlgebraMap univ → ∀ v, TendstoCondition S w.1 w.2 v → v = v₀ := by
  obtain ⟨⟨v₀, hv₀, -⟩, hPowEqMatrix⟩ := hvImpl k D S u₀ hk z₀ hz₀
  obtain ⟨b, hb, hbIImpl⟩ :=
    ((hPowEqMatrix v₀ hv₀).and (Ioo_mem_nhdsGT (by linarith : z₀.1.re < z₀.1.re + δ))).exists
  refine ⟨v₀, ?_⟩
  have hI : Ioo (z₀.1.re - δ) b ∈ 𝓝 z₀.1.re := isOpen_Ioo.mem_nhds ⟨by linarith, hbIImpl.1⟩
  have hreImpl : ∀ᶠ w : ComputableIrreducibleCondition k D × ℂ × ℂ in 𝓝 (u₀, z₀), w.2.1.re ∈ Ioo (z₀.1.re - δ) b :=
    ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).tendsto (u₀, z₀)).eventually hI
  filter_upwards [hb, hreImpl, (continuous_fst.tendsto (u₀, z₀)).eventually hreg] with w hw hByIdentity_276 filterUpwardsContinuousFst hwc v hvx
  obtain ⟨b', ⟨hadm, hM⟩, hb'⟩ := ((hw hwc v hvx).and (Ioo_mem_nhdsGT hByIdentity_276.2)).exists
  have honeImpl : S.M w.1 b' b w.2.1.im = 1 := oneIdentity_374 hc hk S w.1 b' b _ hadm fun x hx t => filterUpwardsContinuousFst ⟨x, t⟩ (by
    show |x - z₀.1.re| ≤ δ
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hb'.1, hByIdentity_276.1, hbIImpl.2])
  rw [honeImpl] at hM
  simpa using hM

theorem curvesConditionPos : CurvesSeparableConditionCondition := by
  intro fieldEqCorollaries curvesCondition_8 k d n Q u₀ L a β hCutEqMin
  have hk := Q.pos
  have lenInProof_12 : ∀ i i', ∀ᶠ x in 𝓝 u₀, (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
      x.2 i ∈ x.1.aevalEqAlgebraMap univ → x.2 i' ∈ x.1.aevalEqAlgebraMap univ → ∀ v v', TendstoCondition Q.S x.1 (x.2 i) v →
        TendstoCondition Q.S x.1 (x.2 i') v' → v = v' := by
    intro i i'
    by_cases hs : (u₀.1.F (u₀.2 i).1).Separable
    swap
    · exact Eventually.of_forall fun _ h => absurd h hs
    by_cases he : u₀.2 i = u₀.2 i'
    swap
    · exact Eventually.of_forall fun _ _ h => absurd h he
    have hci : Continuous fun x : TopologicalSpaceCarrier k (d + 2) n => (x.1, x.2 i) := by fun_prop
    have hci' : Continuous fun x : TopologicalSpaceCarrier k (d + 2) n => (x.1, x.2 i') := by fun_prop
    by_cases hr : (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2
    · obtain ⟨t, ht, hβ⟩ := hCutEqMin.2 i
      obtain ⟨δ, hδ, hDistGtToNNReal⟩ := existsSeparable_3 hCutEqMin.1 ht (hβ ▸ hs)
      rw [← hβ] at hDistGtToNNReal
      obtain ⟨v₀, hv₀⟩ := vIdentity_83 curvesCondition_8 fieldEqCorollaries.nestedInProof_10 hk Q.S u₀.1 (u₀.2 i)
        ⟨mem_univ _, hs, hr⟩ δ hδ (separableInProof_19 fieldEqCorollaries.nestedInProof_2 hk u₀.1 _ δ hDistGtToNNReal)
      have hFilterEqBy : Tendsto (fun x : TopologicalSpaceCarrier k (d + 2) n => (x.1, x.2 i')) (𝓝 u₀) (𝓝 (u₀.1, u₀.2 i)) := by
        rw [he]
        exact hci'.tendsto u₀
      filter_upwards [(hci.tendsto u₀).eventually hv₀, hFilterEqBy.eventually hv₀] with x hx hx' _ _ hc hc' v v' hvImpl hv'
      rw [hx hc v hvImpl, hx' hc' v' hv']
    · have hcont : Continuous fun x : TopologicalSpaceCarrier k (d + 2) n => (x.1.F (x.2 i).1).eval (x.2 i).2 :=
        continuousGtEval_2.comp hci
      filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hr] with x hx _ _ hc
      exact absurd hc.2.2 hx
  obtain ⟨O, hO, hSchemeEqO⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => lenInProof_12 i i').exists_mem
  refine ⟨O, hO, fun u hu i i' hs he => ?_⟩
  obtain ⟨v, hvImpl, hε⟩ := (Q.point u i).2
  obtain ⟨v', hv', hε'⟩ := (Q.point u i').2
  rw [hε, hε', hSchemeEqO u.1 hu i i' hs he (u.2.2.1 i) (u.2.2.1 i') v v' hvImpl hv']

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
