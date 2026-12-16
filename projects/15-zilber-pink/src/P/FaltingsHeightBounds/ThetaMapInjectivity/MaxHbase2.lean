module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition5
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

private theorem isHomogeneousInProof_51 {g M j l : ℕ}
    {G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ}
    (hG : G.IsWeightedHomogeneous (elimInProof_39 g M) (j, l)) : G.IsHomogeneous (j + l) := by
  intro d hd
  have h1 := congrArg (fun p : ℕ × ℕ => p.1 + p.2) (hG hd)
  simp only [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum] at h1 ⊢
  rw [← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with c | c <;> simp [elimInProof_39]

private theorem varsSubsetRange {g M j : ℕ}
    {G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ}
    (hG : G.IsWeightedHomogeneous (elimInProof_39 g M) (j, 0)) :
    (G.vars : Set (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M)) ⊆ Set.range Sum.inl := by
  intro v hvImpl
  rcases v with c | c
  · exact ⟨c, rfl⟩
  · exfalso
    obtain ⟨d, hd, hRangeNotMem⟩ := (mem_vars_iff_mem_support _).mp hvImpl
    have h : ∑ i ∈ d.support, (d i • elimInProof_39 g M i).2 = 0 := by
      have h0 := hG (mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum] at h0
      rw [← Prod.snd_sum, h0]
    have hle : (d (Sum.inr c) • elimInProof_39 g M (Sum.inr c)).2 ≤
        ∑ i ∈ d.support, (d i • elimInProof_39 g M i).2 :=
      Finset.single_le_sum (f := fun i => (d i • elimInProof_39 g M i).2)
        (fun i _ => Nat.zero_le _) hRangeNotMem
    have hvImpl : (d (Sum.inr c) • elimInProof_39 g M (Sum.inr c)).2 = d (Sum.inr c) := by
      simp [elimInProof_39]
    have hpos := Finsupp.mem_support_iff.mp hRangeNotMem
    omega

private def mvPolynomialFrame_4 (g M : ℕ) :
    MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ →ₐ[ℂ]
      MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ :=
  rename (Sum.elim Sum.inl Sum.inl)

private theorem aevalIdentity_459 {g M j : ℕ}
    {G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ}
    (hG : G.IsWeightedHomogeneous (elimInProof_39 g M) (j, 0)) :
    (mvPolynomialFrame_4 g M G).IsWeightedHomogeneous (frameInProof_22 g M) j ∧
      ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
        aeval (elimInProof_35 M τ z) G = aeval (frameInProof_23 M τ) (mvPolynomialFrame_4 g M G) := by
  obtain ⟨G', rfl⟩ :=
    exists_rename_eq_of_vars_subset_range G Sum.inl Sum.inl_injective (varsSubsetRange hG)
  have hG' : G'.IsHomogeneous j := by
    have := isHomogeneousInProof_51 hG
    rw [add_zero] at this
    exact (IsHomogeneous.rename_isHomogeneous_iff Sum.inl_injective).mp this
  have hreImpl : mvPolynomialFrame_4 g M (rename Sum.inl G') = rename Sum.inl G' := by
    simp only [mvPolynomialFrame_4, rename_rename, Sum.elim_comp_inl]
  refine ⟨?_, fun τ z => ?_⟩
  · rw [hreImpl]
    intro d hd
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
    have hw := hG' hu
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rw [Finsupp.weight_apply] at hw
    simpa [frameInProof_22] using hw
  · rw [hreImpl, aeval_rename, aeval_rename]
    congr 1

private theorem cardLeOne_4 {P D : Type*} (F : P → D → ℂ) (s : Finset P)
    (hli : LinearIndependent ℂ (fun G : s => F G.1)) (hF : ∀ G ∈ s, ∀ p p', F G p = F G p') :
    s.card ≤ 1 := by
  classical
  by_cases hD : Nonempty D
  · obtain ⟨p₀⟩ := hD
    let W : Submodule ℂ (D → ℂ) := ℂ ∙ (fun _ => (1 : ℂ))
    have hmem : ∀ G : s, F G.1 ∈ W := fun G => by
      refine Submodule.mem_span_singleton.mpr ⟨F G.1 p₀, ?_⟩
      ext p
      simp [hF G.1 G.2 p₀ p]
    have linearIndependentInProof_54 : LinearIndependent ℂ (fun G : s => (⟨F G.1, hmem G⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hli
    have h1 := linearIndependentInProof_54.fintype_card_le_finrank
    have hW := finrank_span_le_card (R := ℂ) ({fun _ => (1 : ℂ)} : Set (D → ℂ))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at hW
    rw [Fintype.card_coe] at h1
    exact h1.trans hW
  · rcases s.eq_empty_or_nonempty with h | ⟨G, hG⟩
    · simp [h]
    · exact absurd (funext fun p => (hD ⟨p⟩).elim) (hli.ne_zero ⟨G, hG⟩)

private theorem cardLePow_84 {g M j : ℕ} (hj : 1 ≤ j) {artinLSeries : ℝ}
    (hS : ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (frameInProof_22 g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} =>
        aeval (frameInProof_23 M τ.1) G.1) →
      (s.card : ℝ) ≤ artinLSeries * (k : ℝ) ^ (g * (g + 1) / 2))
    (s : Finset (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ))
    (hs : ∀ G ∈ s, G.IsWeightedHomogeneous (elimInProof_39 g M) (j, 0))
    (hli : LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} × (Fin g → ℂ) =>
          aeval (elimInProof_35 M p.1.1 p.2) G.1)) :
    (s.card : ℝ) ≤ artinLSeries * (j : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  set v : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ Frame g M) ℂ →
      {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} → ℂ :=
    fun H τ => aeval (frameInProof_23 M τ.1) H with hvImpl
  have hLinearIndependentIdentity_2 : LinearIndependent ℂ (fun G : s => v (mvPolynomialFrame_4 g M G.1)) := by
    apply LinearIndependent.of_comp
      (LinearMap.funLeft ℂ ℂ (Prod.fst : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} ×
        (Fin g → ℂ) → {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ}))
    convert hli using 1
    funext G p
    simp [LinearMap.funLeft_apply, hvImpl, (aevalIdentity_459 (hs G.1 G.2)).2]
  have hinj : Set.InjOn (mvPolynomialFrame_4 g M) s := by
    intro G₁ h₁ G₂ h₂ h
    have := hLinearIndependentIdentity_2.injective (a₁ := ⟨G₁, h₁⟩) (a₂ := ⟨G₂, h₂⟩) (by simp [h])
    exact congrArg Subtype.val this
  have hLinearIndependentEqBy_29 : LinearIndependent ℂ (fun H : s.image (mvPolynomialFrame_4 g M) => v H.1) := by
    have := LinearIndepOn.image_of_comp (s := (s : Set _)) (mvPolynomialFrame_4 g M) v
      (show LinearIndepOn ℂ (v ∘ mvPolynomialFrame_4 g M) (s : Set _) from hLinearIndependentIdentity_2)
    rw [← Finset.coe_image] at this
    exact this
  have h := hS j hj (s.image (mvPolynomialFrame_4 g M)) (by
    intro H hH
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hH
    exact (aevalIdentity_459 (hs G hG)).1) hLinearIndependentEqBy_29
  rwa [Finset.card_image_of_injOn hinj] at h

private theorem continuousAeval {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ)
    (G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    Continuous (aevalInProof_12 M τ G) := by
  have hp : Continuous fun z => elimInProof_35 M τ z := by
    refine continuous_pi fun v => ?_
    rcases v with c | c
    · exact continuous_const
    · exact (ExistsPartitionApproximatesLinearTheory.differentiableGt hτ.2 c).continuous
  exact (MvPolynomial.continuous_eval G).comp hp

private theorem sumIdentity_695 {g M l : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ)
    {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (G : ι → MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) :
    univIccAeval M l τ (∑ i ∈ t, c i • G i) =
      ∑ i ∈ t, c i • univIccAeval M l τ (G i) := by
  funext a
  have key : ∀ e : (Fin g → ℝ) → ℂ, Continuous e →
      ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
          aevalInProof_12 M τ (∑ i ∈ t, c i • G i) (fun k => (M : ℂ) * x k) * e x =
        ∑ i ∈ t, c i * ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
          aevalInProof_12 M τ (G i) (fun k => (M : ℂ) * x k) * e x := by
    intro e he
    have hint : ∀ i, IntegrableOn (fun x : Fin g → ℝ =>
        aevalInProof_12 M τ (G i) (fun k => (M : ℂ) * x k) * e x)
        (Set.univ.pi fun _ : Fin g => Set.Icc (0 : ℝ) 1) := by
      intro i
      refine ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc) ?_
      refine Continuous.continuousOn (((continuousAeval hτ (G i)).comp ?_).mul he)
      exact continuous_pi fun k => continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_apply k))
    have hslImpl : ∀ z, aevalInProof_12 M τ (∑ i ∈ t, c i • G i) z =
        ∑ i ∈ t, c i * aevalInProof_12 M τ (G i) z := by
      intro z
      simp [aevalInProof_12, map_sum, smul_eq_mul]
    have hfunImpl : (fun x : Fin g → ℝ =>
        aevalInProof_12 M τ (∑ i ∈ t, c i • G i) (fun k => (M : ℂ) * x k) * e x) =
        fun x => ∑ i ∈ t, c i * (aevalInProof_12 M τ (G i) (fun k => (M : ℂ) * x k) * e x) := by
      funext x
      rw [hslImpl, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [hfunImpl, integral_finsetSum _ fun i _ => (hint i).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have he : Continuous fun x : Fin g → ℝ => Complex.exp (-(2 * Real.pi * Complex.I) *
      ∑ k, (((a k : ℕ) : ℤ) : ℂ) * x k) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _
      fun k _ => continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply k))))
  have := key _ he
  simp only [univIccAeval, univIcc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact this

private theorem linearIndependentGtMatrix {g M j l : ℕ} (hM : 0 < M) (hl : 1 ≤ l)
    (hZImpl : MvPolynomialMatrixCondition_10)
    (s : Finset (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ))
    (hs : ∀ G ∈ s, G.IsWeightedHomogeneous (elimInProof_39 g M) (j, l))
    (hli : LinearIndependent ℂ (fun G : s =>
        fun p : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} × (Fin g → ℂ) =>
          aeval (elimInProof_35 M p.1.1 p.2) G.1)) :
    LinearIndependent ℂ (fun G : s =>
      fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} =>
        univIccAeval M l τ.1 G.1) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  apply hli c
  funext p
  obtain ⟨⟨τ, hτ⟩, z⟩ := p
  have hG : (∑ i : s, c i • i.1).IsWeightedHomogeneous (elimInProof_39 g M) (j, l) := by
    rw [← mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (hs i.1 i.2))
  have hcoefImpl : univIccAeval M l τ (∑ i : s, c i • i.1) = 0 := by
    rw [sumIdentity_695 hτ]
    have := congrFun hc ⟨τ, hτ⟩
    simpa [Finset.sum_apply] using this
  have := congrFun (hZImpl g M j l _ τ hM hl hG hτ hcoefImpl) z
  simpa [aevalInProof_12, map_sum, Finset.sum_apply] using this

theorem maxHbase : ArithmeticAbelianHeightsCondition_347 := by
  intro hS hZImpl hC g M
  obtain ⟨artinLSeries, derivationInProof_134⟩ := hS g M
  obtain ⟨SubmoduleCardCondition_3, hKC⟩ := hC g M
  refine ⟨max 1 (max artinLSeries SubmoduleCardCondition_3), fun j l s hs hli => ?_⟩
  have hbase : (1 : ℝ) ≤ ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) :=
    one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 _)
  have hconst : s.card ≤ 1 →
      (s.card : ℝ) ≤ max 1 (max artinLSeries SubmoduleCardCondition_3) * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := by
    intro h
    have h' : (s.card : ℝ) ≤ 1 := by exact_mod_cast h
    have := le_max_left (1 : ℝ) (max artinLSeries SubmoduleCardCondition_3)
    nlinarith
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine hconst (cardLeOne_4
      (fun (G : MvPolynomial (CharZeroDerivationRankGermData g 0 ⊕ CharZeroDerivationRankGermData g 0) ℂ)
        (p : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} × (Fin g → ℂ)) =>
          aeval (elimInProof_35 0 p.1.1 p.2) G) s hli fun G _ p p' => ?_)
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have hp : p = p' :=
        Prod.ext (Subtype.ext (Matrix.ext fun i => Fin.elim0 i)) (funext fun i => Fin.elim0 i)
      rw [hp]
    · have hptImpl : elimInProof_35 0 p.1.1 p.2 = elimInProof_35 0 p'.1.1 p'.2 := by
        funext v
        rcases v with c | c <;> exact (c.1 ⟨0, hg⟩).elim0
      rw [hptImpl]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine hconst (cardLeOne_4
        (fun (G : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ)
          (p : {τ : Matrix (Fin g) (Fin g) ℂ // SiegelImpl τ} × (Fin g → ℂ)) =>
            aeval (elimInProof_35 M p.1.1 p.2) G) s hli fun G hG p p' => ?_)
      have hC0Impl : G = C (G.coeff 0) := by
        by_cases h0 : G = 0
        · simp [h0]
        · exact totalDegree_eq_zero_iff_eq_C.mp
            ((isHomogeneousInProof_51 (hs G hG)).totalDegree h0)
      rw [hC0Impl]
      simp
    · have h := cardLePow_84 hj (fun k hk => derivationInProof_134 k hk) s hs hli
      have hj1 :
          (j : ℝ) ^ (g * (g + 1) / 2) ≤ ((j + 0 + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := by
        calc (j : ℝ) ^ (g * (g + 1) / 2) ≤ ((j + 0 + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; linarith) _
          _ ≤ _ :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.le_add_left 1 _) (Nat.le_add_right _ _)
      have hjpImpl : (0 : ℝ) ≤ (j : ℝ) ^ (g * (g + 1) / 2) := by positivity
      have hK : artinLSeries ≤ max 1 (max artinLSeries SubmoduleCardCondition_3) := (le_max_left _ _).trans (le_max_right _ _)
      have hK0 : (0 : ℝ) ≤ max 1 (max artinLSeries SubmoduleCardCondition_3) := le_trans zero_le_one (le_max_left _ _)
      calc (s.card : ℝ) ≤ artinLSeries * (j : ℝ) ^ (g * (g + 1) / 2) := h
        _ ≤ max 1 (max artinLSeries SubmoduleCardCondition_3) * (j : ℝ) ^ (g * (g + 1) / 2) :=
            mul_le_mul_of_nonneg_right hK hjpImpl
        _ ≤ _ := mul_le_mul_of_nonneg_left hj1 hK0
  · have h := hKC j l hl s hs (linearIndependentGtMatrix hM hl hZImpl s hs hli)
    have hK : SubmoduleCardCondition_3 ≤ max 1 (max artinLSeries SubmoduleCardCondition_3) := (le_max_right _ _).trans (le_max_right _ _)
    calc (s.card : ℝ) ≤ SubmoduleCardCondition_3 * ((j + l + 1 : ℕ) : ℝ) ^ (g * (g + 1) / 2 + g) := h
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (by linarith)

end Arithmetic.AbelianHeights
