import P.MilnorWoodMethod.RootMonodromy.Curves

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
open RootMonodromy CoeffCondition

private lemma prodIdentity_78 {d : ℕ} (b : Fin d → ℂ) (hmonImpl : (orderEqLeadingCoeff b).Monic)
    (hdegImpl : (orderEqLeadingCoeff b).natDegree = d) : ∃ y : Fin d → ℂ, orderEqLeadingCoeff b = ∏ i, (X - C (y i)) := by
  have hroots : Multiset.card (orderEqLeadingCoeff b).roots = (orderEqLeadingCoeff b).natDegree :=
    splits_iff_card_roots.1 (IsAlgClosed.splits _)
  have hlen : (orderEqLeadingCoeff b).roots.toList.length = d := by rw [Multiset.length_toList, hroots, hdegImpl]
  refine ⟨fun i => (orderEqLeadingCoeff b).roots.toList.getD i 0, ?_⟩
  have key : ∀ (l : List ℂ) (n : ℕ), l.length = n →
      ∏ i : Fin n, (X - C (l.getD i 0)) = (l.map fun a => X - C a).prod := by
    intro l n h
    subst h
    rw [← Fin.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [key _ _ hlen]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonImpl hroots,
    ← Multiset.coe_toList (orderEqLeadingCoeff b).roots]
  rw [Multiset.map_coe, Multiset.prod_coe]

private lemma isOpenInjective (n : ℕ) : IsOpen {y : Fin n → ℂ | Function.Injective y} := by
  have : {y : Fin n → ℂ | Function.Injective y} = ⋂ i, ⋂ j, {y | y i = y j → i = j} := by
    ext y
    simp [Function.Injective]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

private lemma isOpenSeparable (nestedInProof : MonicNatDegreeCondition) (d : ℕ) :
    IsOpen {b : Fin d → ℂ | (orderEqLeadingCoeff b).Separable} := by
  refine isOpen_iff_mem_nhds.2 fun b hb => ?_
  obtain ⟨hmonImpl, hdegImpl, -, -, valuationAlgebraMap_5⟩ := nestedInProof d b
  obtain ⟨y, hy⟩ := prodIdentity_78 b hmonImpl hdegImpl
  change (orderEqLeadingCoeff b).Separable at hb
  rw [hy, separable_prod_X_sub_C_iff] at hb
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpenInjective d) y hb
  filter_upwards [valuationAlgebraMap_5 y hy δ hδ] with b' ⟨y', hy', aevalInProof_80⟩
  rw [hy', separable_prod_X_sub_C_iff]
  exact hball (by rwa [mem_ball, dist_eq_norm])

private lemma wNotMemS {s : Set ℂ} (hs : s.Finite) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ s := by
  have : ∀ᶠ w in 𝓝 z, w ∉ s \ {z} :=
    (hs.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w h1 h2
  exact fun hw => h1 ⟨hw, h2⟩

private lemma continuousGtEval_2 {k d : ℕ} :
    Continuous fun w : ComputableIrreducibleCondition k d × ℂ × ℂ => (w.1.F w.2.1).eval w.2.2 := by
  simp only [ComputableIrreducibleCondition.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul]
  fun_prop

theorem curvesCondition_28 : CurvesCondition_8 := by
  intro fieldEqCorollaries curvesCondition_11 k d n Q A Ω v hR H x x' g hH hnorm hper sliceInProof_18 hx0 hmonomial
  classical
  have hk : 0 < k := Q.pos
  have hcov : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.2 A.principal.covering
  let W : Set (ℝ × ℂ) := {p | (H p).ValuationCondition}
  let S : ℝ → Set ℂ := fun θ => {l | (θ, l) ∈ W}
  have valuationAlgebraMap_5 : ∀ θ z, ∀ᶠ l in 𝓝[≠] z, l ∈ S θ := fun θ z => by
    filter_upwards [wNotMemS (sliceInProof_18 θ).1 z] with l hl
    show (H (θ, l)).ValuationCondition
    simpa using hl
  have oneLeExpExp : ∀ p i, ((H p).1.F ((H p).2 i).1).IsRoot ((H p).2 i).2 := by
    rintro ⟨θ, z⟩ i
    have hc : Continuous fun l : ℂ => ((H (θ, l)).1.F ((H (θ, l)).2 i).1).eval ((H (θ, l)).2 i).2 :=
      continuousGtEval_2.comp ((continuous_fst.comp (hH.comp (Continuous.prodMk_right θ))).prodMk
        (((continuous_apply i).comp (continuous_snd.comp (hH.comp (Continuous.prodMk_right θ))))))
    have hclImpl : IsClosed {l : ℂ | ((H (θ, l)).1.F ((H (θ, l)).2 i).1).eval ((H (θ, l)).2 i).2 = 0} :=
      isClosed_eq hc continuous_const
    have ht : Tendsto (fun l : ℂ => l) (𝓝[≠] z) (𝓝 z) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine hclImpl.mem_of_tendsto ht ?_
    filter_upwards [valuationAlgebraMap_5 θ z] with l hl
    exact (hl.2.1 i).2.2
  have hWopen : IsOpen W := by
    have : W = {p | (orderEqLeadingCoeff (H p).1.2).Separable} ∩
        (⋂ i, {p | ((H p).1.F ((H p).2 i).1).Separable}) ∩
        {p | Function.Injective fun i => ((H p).2 i).1} := by
      refine Set.ext fun p => ⟨fun ⟨⟨_, h1⟩, h2, h3⟩ => ⟨⟨h1, mem_iInter.2 fun i => (h2 i).2.1⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(hnorm p).1, h1⟩, fun i => ⟨mem_univ _, mem_iInter.1 h2 i, oneLeExpExp p i⟩, h3⟩⟩
    rw [this]
    have hsep := (fieldEqCorollaries.nestedInProof_2 k (d + 2) hk).2.1
    have hc2Impl : Continuous fun p => (H p).1.2 := continuous_snd.comp (continuous_fst.comp hH)
    have hci : ∀ i, Continuous fun p => ((H p).2 i).1 := fun i =>
      continuous_fst.comp ((continuous_apply i).comp (continuous_snd.comp hH))
    have oneMemPow : IsOpen {p | (orderEqLeadingCoeff (H p).1.2).Separable} :=
      (isOpenSeparable fieldEqCorollaries.nestedInProof (d + 2)).preimage hc2Impl
    have powBoundInProof : IsOpen (⋂ i, {p | ((H p).1.F ((H p).2 i).1).Separable}) :=
      isOpen_iInter_of_finite fun i =>
        hsep.preimage (f := fun p => ((H p).1, ((H p).2 i).1)) ((continuous_fst.comp hH).prodMk (hci i))
    have oneBound : IsOpen {p | Function.Injective fun i => ((H p).2 i).1} :=
      (isOpenInjective n).preimage (f := fun p i => ((H p).2 i).1) (continuous_pi hci)
    exact (oneMemPow.inter powBoundInProof).inter oneBound
  obtain ⟨e, he, heH⟩ : ∃ e : ℝ → ℂ → AtTopMeasureCondition k (d + 2) n, (∀ θ l (h : l ∈ S θ), e θ l = ⟨H (θ, l), h⟩) ∧
      ∀ θ θ' l, H (θ, l) = H (θ', l) → e θ l = e θ' l := by
    refine ⟨fun θ l => if h : (H (θ, l)).ValuationCondition then ⟨H (θ, l), h⟩ else x 0, fun θ l h => ?_, fun θ θ' l h => ?_⟩
    · have h' : (H (θ, l)).ValuationCondition := h
      simp [h']
    · simp only [h]
  have hS0 : ∀ θ, (0 : ℂ) ∈ S θ := fun θ => by
    show (H (θ, 0)).ValuationCondition
    rw [← (sliceInProof_18 θ).2.1]
    exact (x θ).2
  have hS1 : ∀ θ, (1 : ℂ) ∈ S θ := fun θ => by
    show (H (θ, 1)).ValuationCondition
    rw [← (sliceInProof_18 θ).2.2]
    exact (x' θ).2
  have hex : ∀ θ, e θ 0 = x θ := fun θ => by
    rw [he θ 0 (hS0 θ)]
    exact Subtype.ext (sliceInProof_18 θ).2.1.symm
  have hex' : ∀ θ, e θ 1 = x' θ := fun θ => by
    rw [he θ 1 (hS1 θ)]
    exact Subtype.ext (sliceInProof_18 θ).2.2.symm
  have hIsPreconnectedIdentity : ∀ θ, IsPreconnected (S θ) := fun θ => by
    have : S θ = {l | ¬(H (θ, l)).ValuationCondition}ᶜ := by
      ext l
      simp [S, W]
    rw [this]
    exact ((sliceInProof_18 θ).1.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have heW : ContinuousOn (fun p : ℝ × ℂ => e p.1 p.2) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun p : ℝ × ℂ => e p.1 p.2) = fun p => ⟨H p.1, p.2⟩ := by
      funext p
      exact he p.1.1 p.1.2 p.2
    rw [this]
    exact (hH.comp continuous_subtype_val).subtype_mk _
  have triMapIntCastEq : ∀ θ, ContinuousOn (e θ) (S θ) := fun θ =>
    heW.comp (Continuous.prodMk_right θ).continuousOn
      (fun _ hl => hl : MapsTo (fun l : ℂ => (θ, l)) (S θ) W)
  have hxc : Continuous x := continuous_induced_rng.2 <| by
    have : Subtype.val ∘ x = fun θ => H (θ, 0) := funext fun θ => (sliceInProof_18 θ).2.1
    rw [this]
    exact hH.comp (Continuous.prodMk_left 0)
  have mvPowerSeriesPderiv : IsClopen Ω := hR.1
  have icc_27 : ∀ θ, x θ ∈ Ω := fun θ =>
    (isPreconnected_range hxc).subset_isClopen mvPowerSeriesPderiv ⟨x 0, mem_range_self 0, hx0⟩ (mem_range_self θ)
  have hProdMkRight : ∀ θ, ∀ l ∈ S θ, e θ l ∈ Ω := fun θ l hl =>
    ((hIsPreconnectedIdentity θ).image _ (triMapIntCastEq θ)).subset_isClopen mvPowerSeriesPderiv
      ⟨e θ 0, mem_image_of_mem _ (hS0 θ), by rw [hex θ]; exact icc_27 θ⟩ (mem_image_of_mem _ hl)
  have encardEuclideanGeometry : ∀ θ, ∀ z ∈ univ \ S θ, ContinuousOnIccCondition A.G A.π (fun s => e θ (z + s)) (· = 1) := by
    intro θ z _
    obtain ⟨O, hO, hloc⟩ := curvesCondition_11 k d n Q A Ω v hR (H (θ, z)) (hnorm _)
    have h1 : ∀ᶠ l in 𝓝 z, H (θ, l) ∈ O :=
      (hH.comp (Continuous.prodMk_right θ)).continuousAt.preimage_mem_nhds hO
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (valuationAlgebraMap_5 θ z))
    unfold ContinuousOnIccCondition
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₂)] with r hr γ naturalInProof_45 hCircleMapIdentity g' hg'
    have hdist : ∀ φ : ℝ, dist (z + circleMap 0 r φ) z = r := fun φ => by
      rw [dist_eq_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hr.1]
    have hmem : ∀ φ : ℝ, z + circleMap 0 r φ ∈ S θ := fun φ => by
      refine hb₂ ((hdist φ).trans_lt (hr.2.trans_le (min_le_right _ _))) ?_
      intro h
      have := hdist φ
      rw [h, dist_self] at this
      exact hr.1.ne this
    have hLeTransIdentity_46 : Continuous fun φ => e θ (z + circleMap 0 r φ) :=
      (triMapIntCastEq θ).comp_continuous (continuous_const.add (continuous_circleMap 0 r)) hmem
    have hl : ContinuousCondition A (fun φ => e θ (z + circleMap 0 r φ)) g' :=
      ((fieldEqCorollaries.nestedInProof_3 _ A g').1 _ hLeTransIdentity_46).1 γ naturalInProof_45 hCircleMapIdentity hg'
    refine hloc _ g' (hProdMkRight θ _ (hmem 0)) (fun φ => ?_) hl
    show (e θ (z + circleMap 0 r φ)).1 ∈ O
    rw [he θ _ (hmem φ)]
    exact hb₁ ((hdist φ).trans_lt (hr.2.trans_le (min_le_left _ _)))
  obtain ⟨γ, naturalInProof_45, hCircleMapIdentity, hCardLeG_3⟩ := hmonomial
  have hlift : ∀ θ, ∃ τ : ℂ → A.Z, ContinuousOn τ (S θ) ∧ τ 0 = γ θ ∧ ∀ s, A.π (τ s) = e θ s := by
    intro θ
    obtain ⟨-, hl⟩ := fieldEqCorollaries.nestedInProof_9 (AtTopMeasureCondition k (d + 2) n) A.Z A.G A.π (e θ) univ (S θ) A.principal
      isOpen_univ convex_univ (subset_univ _) (fun z _ => valuationAlgebraMap_5 θ z) (triMapIntCastEq θ) (encardEuclideanGeometry θ)
    exact hl 0 (γ θ) (by rw [hCircleMapIdentity, hex])
  choose τ hCardLeG inlInProof_57 hKey using hlift
  have hfam : Continuous fun θ => τ θ 1 :=
    fieldEqCorollaries.nestedInProof_8 ℝ (AtTopMeasureCondition k (d + 2) n) A.Z A.π W (fun p => τ p.1 p.2) hcov hWopen
      (heW.congr fun p _ => hKey p.1 p.2) (fun θ => ⟨hS0 θ, hS1 θ, hIsPreconnectedIdentity θ, hCardLeG θ⟩)
      (by convert naturalInProof_45 using 1; funext θ; exact inlInProof_57 θ)
  have hMulIdentity_179 : S (2 * Real.pi) = S 0 := by
    ext l
    show (H _).ValuationCondition ↔ (H _).ValuationCondition
    rw [hper]
  have hMulIdentity_168 : e (2 * Real.pi) = e 0 := funext fun l => heH _ _ l (hper l)
  have huniq : τ (2 * Real.pi) 1 = g • τ 0 1 := by
    have : PreconnectedSpace (S 0) := isPreconnected_iff_preconnectedSpace.1 (hIsPreconnectedIdentity 0)
    have h1 : Continuous fun w : S 0 => τ (2 * Real.pi) w := by
      have := hCardLeG (2 * Real.pi)
      rw [hMulIdentity_179] at this
      exact continuousOn_iff_continuous_domRestrict.1 this
    have h2 : Continuous fun w : S 0 => g • τ 0 w :=
      (A.principal.cont g).comp (continuousOn_iff_continuous_domRestrict.1 (hCardLeG 0))
    have := hcov.eq_of_comp_eq h1 h2
      (funext fun w => by
        show A.π (τ (2 * Real.pi) w) = A.π (g • τ 0 w)
        rw [hKey, A.principal.inv, hKey, hMulIdentity_168])
      ⟨0, hS0 0⟩ (by
        show τ (2 * Real.pi) 0 = g • τ 0 0
        rw [inlInProof_57, inlInProof_57, hCardLeG_3])
    exact congrFun this ⟨1, hS1 0⟩
  refine ⟨by rw [← hex' 0]; exact hProdMkRight 0 1 (hS1 0), ?_⟩
  unfold ContinuousCondition
  exact ⟨fun θ => τ θ 1, hfam, fun θ => by rw [hKey, hex'], huniq⟩

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
