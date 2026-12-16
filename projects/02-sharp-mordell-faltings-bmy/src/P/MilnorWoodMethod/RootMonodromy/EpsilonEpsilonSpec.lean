import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.RootMonodromy

variable {k d : ℕ}

private lemma rootSetIffIsRoot (u : ComputableIrreducibleCondition k d) {T y : ℂ} (hs : (u.F T).Separable) :
    y ∈ (u.F T).rootSet ℂ ↔ (u.F T).IsRoot y := by
  simp [mem_rootSet, hs.ne_zero]

private lemma continuousGt_15 (t : ℝ) : Continuous fun s : ℝ => (⟨s, t⟩ : ℂ) := by
  have h : (fun s : ℝ => (⟨s, t⟩ : ℂ)) = fun s : ℝ => (s : ℂ) + (t : ℂ) * Complex.I := by
    funext s
    apply Complex.ext <;> simp
  rw [h]
  fun_prop

private lemma continuousGt_17 (x : ℝ) : Continuous fun s : ℝ => (⟨x, s⟩ : ℂ) := by
  have h : (fun s : ℝ => (⟨x, s⟩ : ℂ)) = fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I := by
    funext s
    apply Complex.ext <;> simp
  rw [h]
  fun_prop

private lemma normLeAdd_15 (p q : ℝ) (T : ℂ) : ‖(⟨p, q⟩ : ℂ) - T‖ ≤ |p - T.re| + |q - T.im| := by
  simpa using Complex.norm_le_abs_re_add_abs_im ((⟨p, q⟩ : ℂ) - T)

private lemma existsContinuousOnBall_2 (hP : TopBotFinrankBoundBotData) (hk : 0 < k) (u : ComputableIrreducibleCondition k d) {T₀ y₀ : ℂ}
    (hs : (u.F T₀).Separable) (hr : (u.F T₀).IsRoot y₀) :
    ∃ δ > 0, ∃ σ : ℂ → ℂ, ContinuousOn σ (ball T₀ δ) ∧
      (∀ T ∈ ball T₀ δ, (u.F T).Separable ∧ (u.F T).IsRoot (σ T)) ∧ σ T₀ = y₀ ∧
      ∀ᶠ w in 𝓝 (T₀, y₀), (u.F w.1).IsRoot w.2 → w.2 = σ w.1 := by
  obtain ⟨hcov, hopen, -⟩ := hP k d hk
  let z₀ : {z : (ComputableIrreducibleCondition k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := ⟨((u, T₀), y₀), hr⟩
  obtain ⟨e, hz₀, hpe⟩ := hcov.isLocalHomeomorphOn z₀ hs
  have hι : Continuous fun T : ℂ => (u, T) := continuous_const.prodMk continuous_id
  have hLine_2 : e z₀ = (u, T₀) := (congrFun hpe z₀).symm
  have hmem : (fun T : ℂ => (u, T)) ⁻¹' (e.target ∩ {w | (w.1.F w.2).Separable}) ∈ 𝓝 T₀ := by
    apply hι.continuousAt.preimage_mem_nhds
    apply (e.open_target.inter hopen).mem_nhds
    exact ⟨hLine_2 ▸ e.map_source hz₀, hs⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨δ, hδ, fun T => (e.symm (u, T)).1.2, ?_, ?_, ?_, ?_⟩
  · exact (continuous_snd.comp continuous_subtype_val).comp_continuousOn
      (e.continuousOn_symm.comp hι.continuousOn fun T hT => (hball hT).1)
  · intro T hT
    refine ⟨(hball hT).2, ?_⟩
    have h1 : (e.symm (u, T)).1.1 = (u, T) := (congrFun hpe _).trans (e.right_inv (hball hT).1)
    have h2 := (e.symm (u, T)).2
    rw [h1] at h2
    exact h2
  · show (e.symm (u, T₀)).1.2 = y₀
    rw [← hLine_2, e.left_inv hz₀]
  · obtain ⟨O, hO, hGt_25⟩ := isOpen_induced_iff.1 e.open_source
    have hAevalXIdentity : z₀.1 ∈ O := by
      rw [← hGt_25] at hz₀
      exact hz₀
    have hc : Continuous fun w : ℂ × ℂ => ((u, w.1), w.2) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hO.mem_nhds hAevalXIdentity)] with w hw oneLeExpExp
    let z : {z : (ComputableIrreducibleCondition k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} := ⟨((u, w.1), w.2), oneLeExpExp⟩
    have hz : z ∈ e.source := by
      rw [← hGt_25]
      exact hw
    have hValueEqZero_24 : e z = (u, w.1) := (congrFun hpe z).symm
    show w.2 = (e.symm (u, w.1)).1.2
    rw [← hValueEqZero_24, e.left_inv hz]

private lemma eqOnInProof_4 (hP : TopBotFinrankBoundBotData) (hk : 0 < k) (u : ComputableIrreducibleCondition k d) {s : Set ℝ}
    (hs : IsPreconnected s) {c γ₁ γ₂ : ℝ → ℂ} (hc : ContinuousOn c s) (h₁ : ContinuousOn γ₁ s)
    (h₂ : ContinuousOn γ₂ s) (hsep : ∀ r ∈ s, (u.F (c r)).Separable)
    (hr₁ : ∀ r ∈ s, (u.F (c r)).IsRoot (γ₁ r)) (hr₂ : ∀ r ∈ s, (u.F (c r)).IsRoot (γ₂ r))
    {r₀ : ℝ} (hr₀ : r₀ ∈ s) (he : γ₁ r₀ = γ₂ r₀) : EqOn γ₁ γ₂ s := by
  intro r hr
  have key := hs.induction₂' (fun x y => (γ₁ x = γ₂ x ↔ γ₁ y = γ₂ y)) ?_
    (fun x y z _ _ _ hxy hyz => hxy.trans hyz) hr₀ hr
  · exact key.1 he
  intro x hx
  by_cases hx' : γ₁ x = γ₂ x
  · obtain ⟨δ, -, σ, -, -, -, logHeightLeFinrank⟩ := existsContinuousOnBall_2 hP hk u (hsep x hx) (hr₁ x hx)
    have t₁ : Tendsto (fun y => (c y, γ₁ y)) (𝓝[s] x) (𝓝 (c x, γ₁ x)) :=
      (hc x hx).prodMk_nhds (h₁ x hx)
    have t₂ : Tendsto (fun y => (c y, γ₂ y)) (𝓝[s] x) (𝓝 (c x, γ₁ x)) := by
      rw [hx']
      exact (hc x hx).prodMk_nhds (h₂ x hx)
    filter_upwards [t₁.eventually logHeightLeFinrank, t₂.eventually logHeightLeFinrank, self_mem_nhdsWithin] with y hy₁ hy₂ hysImpl
    have hy : γ₁ y = γ₂ y := (hy₁ (hr₁ y hysImpl)).trans (hy₂ (hr₂ y hysImpl)).symm
    simp [hx', hy]
  · have hNeInProof : ∀ᶠ y in 𝓝[s] x, γ₁ y ≠ γ₂ y :=
      ((h₁ x hx).prodMk_nhds (h₂ x hx)).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem hx')
    filter_upwards [hNeInProof] with y hy
    simp [hx', hy]

private lemma existsIoo (hP : TopBotFinrankBoundBotData) (hk : 0 < k) (u : ComputableIrreducibleCondition k d) {p q : ℝ}
    (hpq : p < q) : ∃ x ∈ Ioo p q, ∀ t, CoeffEvalCondition u x t := by
  have hfin : (Complex.re '' {T | ¬(u.F T).Separable}).Finite :=
    ((hP k d hk).2.2 u).2.1.image _
  obtain ⟨x, hx, hxs⟩ := ((Set.Ioo_infinite hpq).sdiff hfin).nonempty
  refine ⟨x, hx, fun t => ?_⟩
  by_contra h
  exact hxs ⟨⟨x, t⟩, h, rfl⟩

private def IooContinuousOnCondition (S : Frame k d) (u : ComputableIrreducibleCondition k d) (a b : ℝ) (l : Fin k → ℂ) (z : ℂ × ℂ)
    (v : ℂ) : Prop :=
  ∃ x' j, x' ∈ Ioo a b ∧ x' ≤ z.1.re ∧ (∀ t, CoeffEvalCondition u x' t) ∧ ∃ η : ℝ → ℂ,
    ContinuousOn η (Icc x' z.1.re) ∧
    (∀ s ∈ Icc x' z.1.re, CoeffEvalCondition u s z.1.im ∧ (u.F ⟨s, z.1.im⟩).IsRoot (η s)) ∧
    η x' = S.Y j (u, x', z.1.im) ∧ η z.1.re = z.2 ∧ v = l j

private lemma iccIccSubsetIccEq (hP : TopBotFinrankBoundBotData) (hk : 0 < k) {S : Frame k d} {u : ComputableIrreducibleCondition k d}
    {a b : ℝ} {l : Fin k → ℂ}
    (hl : ∀ a' b' h j, a < a' → b' < b → IntegralIdentityLogCondition u a' b' h → l (S.M u a' b' h j) = l j)
    {z : ℂ × ℂ} {x₁ x₂ : ℝ} {j₁ j₂ : Fin k} {η₁ η₂ : ℝ → ℂ}
    (hx₁ : x₁ ∈ Ioo a b) (hx₂ : x₂ ∈ Ioo a b) (h12 : x₁ ≤ x₂) (hMulMemLattice_2 : x₂ ≤ z.1.re)
    (hc₁ : ∀ t, CoeffEvalCondition u x₁ t) (hc₂ : ∀ t, CoeffEvalCondition u x₂ t)
    (hη₁ : ContinuousOn η₁ (Icc x₁ z.1.re)) (hη₂ : ContinuousOn η₂ (Icc x₂ z.1.re))
    (hr₁ : ∀ s ∈ Icc x₁ z.1.re, CoeffEvalCondition u s z.1.im ∧ (u.F ⟨s, z.1.im⟩).IsRoot (η₁ s))
    (hr₂ : ∀ s ∈ Icc x₂ z.1.re, CoeffEvalCondition u s z.1.im ∧ (u.F ⟨s, z.1.im⟩).IsRoot (η₂ s))
    (hs₁ : η₁ x₁ = S.Y j₁ (u, x₁, z.1.im)) (hs₂ : η₂ x₂ = S.Y j₂ (u, x₂, z.1.im))
    (he₁ : η₁ z.1.re = z.2) (he₂ : η₂ z.1.re = z.2) : l j₁ = l j₂ := by
  have hsub : Icc x₁ x₂ ⊆ Icc x₁ z.1.re := Icc_subset_Icc le_rfl hMulMemLattice_2
  have hsubImpl : Icc x₂ z.1.re ⊆ Icc x₁ z.1.re := Icc_subset_Icc h12 le_rfl
  have hadm : IntegralIdentityLogCondition u x₁ x₂ z.1.im := ⟨h12, fun s => ⟨hc₁ s, hc₂ s⟩, fun s hs => (hr₁ s (hsub hs)).1⟩
  obtain ⟨η, hPowerSeriesIdentity_3, hMulEqMulNonneg_4, hValueNonneg_4, lamInProof_91⟩ := S.cross u x₁ x₂ z.1.im j₁ hadm
  have hA : η₁ x₂ = η x₂ :=
    eqOnInProof_4 hP hk u isPreconnected_Icc (continuousGt_15 _).continuousOn (hη₁.mono hsub) hPowerSeriesIdentity_3
      (fun s hs => (hr₁ s (hsub hs)).1) (fun s hs => (hr₁ s (hsub hs)).2) hMulEqMulNonneg_4
      (left_mem_Icc.2 h12) (hs₁.trans hValueNonneg_4.symm) (right_mem_Icc.2 h12)
  have hB : η₁ x₂ = η₂ x₂ :=
    eqOnInProof_4 hP hk u isPreconnected_Icc (continuousGt_15 _).continuousOn (hη₁.mono hsubImpl) hη₂
      (fun s hs => (hr₂ s hs).1) (fun s hs => (hr₁ s (hsubImpl hs)).2) (fun s hs => (hr₂ s hs).2)
      (right_mem_Icc.2 hMulMemLattice_2) (he₁.trans he₂.symm) (left_mem_Icc.2 hMulMemLattice_2)
  have hY : S.Y (S.M u x₁ x₂ z.1.im j₁) (u, x₂, z.1.im) = S.Y j₂ (u, x₂, z.1.im) :=
    lamInProof_91.symm.trans (hA.symm.trans (hB.trans hs₂))
  have hj : S.M u x₁ x₂ z.1.im j₁ = j₂ :=
    (S.line u x₂ z.1.im hc₂).1.injOn (mem_univ _) (mem_univ _) hY
  rw [← hj, hl x₁ x₂ z.1.im j₁ hx₁.1 hx₂.2 hadm]

private lemma leTotalEq (hP : TopBotFinrankBoundBotData) (hk : 0 < k) {S : Frame k d} {u : ComputableIrreducibleCondition k d}
    {a b : ℝ} {l : Fin k → ℂ}
    (hl : ∀ a' b' h j, a < a' → b' < b → IntegralIdentityLogCondition u a' b' h → l (S.M u a' b' h j) = l j)
    {z : ℂ × ℂ} {v₁ v₂ : ℂ} (h₁ : IooContinuousOnCondition S u a b l z v₁) (h₂ : IooContinuousOnCondition S u a b l z v₂) :
    v₁ = v₂ := by
  obtain ⟨x₁, j₁, hx₁, hSubDistinct, hc₁, η₁, hη₁, hr₁, hs₁, he₁, rfl⟩ := h₁
  obtain ⟨x₂, j₂, hx₂, hMulMemLattice_2, hc₂, η₂, hη₂, hr₂, hs₂, he₂, rfl⟩ := h₂
  rcases le_total x₁ x₂ with h | h
  · exact iccIccSubsetIccEq hP hk hl hx₁ hx₂ h hMulMemLattice_2 hc₁ hc₂ hη₁ hη₂ hr₁ hr₂ hs₁ hs₂ he₁ he₂
  · exact (iccIccSubsetIccEq hP hk hl hx₂ hx₁ h hSubDistinct hc₂ hc₁ hη₂ hη₁ hr₂ hr₁ hs₂ hs₁ he₂ he₁).symm

private lemma existsUniv_2 (hP : TopBotFinrankBoundBotData) (hk : 0 < k) (S : Frame k d)
    (u : ComputableIrreducibleCondition k d) {a b : ℝ} (l : Fin k → ℂ) {z : ℂ × ℂ}
    (hz : z ∈ u.aevalEqAlgebraMap {T | T.re ∈ Ioo a b}) :
    ∃ j, ∀ᶠ z' in 𝓝[u.aevalEqAlgebraMap univ] z, IooContinuousOnCondition S u a b l z' (l j) := by
  obtain ⟨hzs, hsep, oneLeExpExp⟩ := hz
  obtain ⟨δ, hδ, σ, cardInProof_127, hσ, hAlgebraMapIdentity_11, logHeightLeFinrank⟩ := existsContinuousOnBall_2 hP hk u hsep oneLeExpExp
  have hlt : max a (z.1.re - δ / 2) < z.1.re := max_lt hzs.1 (by linarith)
  obtain ⟨x', hx', hcol⟩ := existsIoo hP hk u hlt
  have hLeMaxLeftIdentity_15 : a < x' := (le_max_left _ _).trans_lt hx'.1
  have hSubEqLeMaxRight : z.1.re - δ / 2 < x' := (le_max_right _ _).trans_lt hx'.1
  have hε : 0 < z.1.re - x' := sub_pos.2 hx'.2
  have hinImpl : ∀ p q : ℝ, |p - z.1.re| ≤ z.1.re - x' → |q - z.1.im| < δ / 2 →
      (⟨p, q⟩ : ℂ) ∈ ball z.1 δ := by
    intro p q hp hq
    rw [mem_ball, dist_eq_norm]
    have := normLeAdd_15 p q z.1
    linarith
  have hLocEqPos : σ ⟨x', z.1.im⟩ ∈ (u.F ⟨x', z.1.im⟩).rootSet ℂ := by
    have h := hσ _ (hinImpl x' z.1.im (by rw [abs_sub_comm, abs_of_pos hε]) (by simpa using half_pos hδ))
    exact (rootSetIffIsRoot u h.1).2 h.2
  obtain ⟨j, -, hj⟩ := (S.line u x' z.1.im hcol).1.surjOn hLocEqPos
  refine ⟨j, ?_⟩
  have valuationAlgebraMap_5 : ∀ᶠ z' in 𝓝 z, z'.1 ∈ ball z.1 (min (z.1.re - x') (δ / 2)) :=
    continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds z.1 (lt_min hε (half_pos hδ)))
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds logHeightLeFinrank, nhdsWithin_le_nhds valuationAlgebraMap_5]
    with z' hHoIdentity lineInProof_3 lineInProof_2
  obtain ⟨-, hsepImpl, hPolynomialIdentity_9⟩ := hHoIdentity
  rw [mem_ball, dist_eq_norm, lt_min_iff] at lineInProof_2
  have hreImpl := Complex.abs_re_le_norm (z'.1 - z.1)
  have himImpl := Complex.abs_im_le_norm (z'.1 - z.1)
  rw [Complex.sub_re] at hreImpl
  rw [Complex.sub_im] at himImpl
  have hByIdentity_732 : x' ≤ z'.1.re := by
    have := neg_abs_le (z'.1.re - z.1.re)
    linarith
  have icc_28 : ∀ s ∈ Icc x' z'.1.re, (⟨s, z'.1.im⟩ : ℂ) ∈ ball z.1 δ := by
    intro s hs
    refine hinImpl s _ (abs_le.2 ⟨by linarith [hs.1], ?_⟩) (by linarith)
    have := le_abs_self (z'.1.re - z.1.re)
    linarith [hs.2]
  refine ⟨x', j, ⟨hLeMaxLeftIdentity_15, hx'.2.trans hzs.2⟩, hByIdentity_732, hcol, fun s => σ ⟨s, z'.1.im⟩,
    cardInProof_127.comp (continuousGt_15 _).continuousOn icc_28, fun s hs => hσ _ (icc_28 s hs), ?_, ?_, rfl⟩
  ·
    have isLeftInProof_7 : ∀ s ∈ uIcc z.1.im z'.1.im, (⟨x', s⟩ : ℂ) ∈ ball z.1 δ := by
      intro s hs
      refine hinImpl x' s (by rw [abs_sub_comm, abs_of_pos hε]) ?_
      have := abs_sub_left_of_mem_uIcc hs
      linarith
    have hLocGt : Continuous fun s : ℝ => S.Y j (u, x', s) := by
      refine continuous_iff_continuousAt.2 fun s => ?_
      exact ContinuousAt.comp (g := S.Y j) (f := fun s : ℝ => (u, x', s))
        ((S.line u x' s hcol).2.1 j) (by fun_prop)
    have := eqOnInProof_4 hP hk u isPreconnected_uIcc (continuousGt_17 x').continuousOn
      (cardInProof_127.comp (continuousGt_17 x').continuousOn isLeftInProof_7) hLocGt.continuousOn
      (fun s hs => (hσ _ (isLeftInProof_7 s hs)).1) (fun s hs => (hσ _ (isLeftInProof_7 s hs)).2)
      (fun s _ => (rootSetIffIsRoot u (hcol s)).1
        ((S.line u x' s hcol).1.mapsTo (mem_univ j)))
      left_mem_uIcc hj.symm right_mem_uIcc
    exact this
  · rw [lineInProof_3 hPolynomialIdentity_9]

theorem epsilonEpsilonSpec_2 : ArithmeticCondition_427 := by
  intro hP _ k d S u a b l hk hl
  let e : ℂ × ℂ → ℂ := fun z => Classical.epsilon (IooContinuousOnCondition S u a b l z)
  have he : ∀ z v, IooContinuousOnCondition S u a b l z v → e z = v := fun z v hvImpl =>
    leTotalEq hP hk hl (Classical.epsilon_spec ⟨v, hvImpl⟩) hvImpl
  refine ⟨e, fun z hz => ?_, fun x hx hcol t j => he _ _ ?_⟩
  · obtain ⟨j, hj⟩ := existsUniv_2 hP hk S u l hz
    have hzjImpl : e z = l j := he z _ (hj.self_of_nhdsWithin ⟨mem_univ _, hz.2.1, hz.2.2⟩)
    refine ⟨hzjImpl ▸ mem_range_self j, ?_⟩
    filter_upwards [hj] with z' hz'
    rw [he z' _ hz', hzjImpl]
  · refine ⟨x, j, hx, le_rfl, hcol, fun _ => S.Y j (u, x, t), continuousOn_const, ?_, rfl, rfl, rfl⟩
    intro s hs
    obtain rfl : s = x := le_antisymm hs.2 hs.1
    exact ⟨hcol t, (rootSetIffIsRoot u (hcol t)).1 ((S.line u s t hcol).1.mapsTo (mem_univ j))⟩

end Arithmetic.MilnorWood.RootMonodromy
