import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.RootMonodromy.RectangleEventuallyLeAtBotTheory

variable {k d : ℕ}

theorem isRootInProof_3 {p : ℂ[X]} {y : ℂ} (hy : y ∈ p.rootSet ℂ) : p.IsRoot y := by
  have := (Polynomial.mem_rootSet.mp hy).2
  simpa [Polynomial.aeval_def, Polynomial.IsRoot] using this

theorem yMemRootSet {p : ℂ[X]} {y : ℂ} (hp : p.Separable) (hy : p.IsRoot y) :
    y ∈ p.rootSet ℂ :=
  Polynomial.mem_rootSet.mpr ⟨hp.ne_zero, by simpa [Polynomial.aeval_def] using hy⟩

theorem isRootInProof (S : Frame k d) (u : ComputableIrreducibleCondition k d) {x t : ℝ} (hl : ∀ t, CoeffEvalCondition u x t) (j : Fin k) :
    (u.F ⟨x, t⟩).IsRoot (S.Y j (u, x, t)) :=
  isRootInProof_3 ((S.line u x t hl).1.mapsTo (mem_univ j))

theorem yIdentity_44 (S : Frame k d) (u : ComputableIrreducibleCondition k d) {x t : ℝ} (hl : ∀ t, CoeffEvalCondition u x t) {y : ℂ}
    (hy : (u.F ⟨x, t⟩).IsRoot y) : ∃ j, S.Y j (u, x, t) = y := by
  obtain ⟨j, -, hj⟩ := (S.line u x t hl).1.surjOn (yMemRootSet (hl t) hy)
  exact ⟨j, hj⟩

theorem jIdentity_8 (S : Frame k d) (u : ComputableIrreducibleCondition k d) {x t : ℝ} (hl : ∀ t, CoeffEvalCondition u x t) {j j' : Fin k}
    (h : S.Y j (u, x, t) = S.Y j' (u, x, t)) : j = j' :=
  (S.line u x t hl).1.injOn (mem_univ j) (mem_univ j') h

theorem continuousAtGt_4 (S : Frame k d) (u : ComputableIrreducibleCondition k d) {T : ℂ} (hl : ∀ t, CoeffEvalCondition u T.re t) (j : Fin k) :
    ContinuousAt (fun T' : ℂ => S.Y j (u, T'.re, T'.im)) T :=
  ContinuousAt.comp (g := S.Y j) (f := fun T' : ℂ => (u, T'.re, T'.im))
    ((S.line u T.re T.im hl).2.1 j) (by fun_prop)

theorem connectedComponentInMembership_2 {E : Set (ℂ × ℂ)} {P : Set ℂ} (hP : IsPreconnected P)
    {f : ℂ → ℂ} (hf : ContinuousOn f P) (hE : ∀ T ∈ P, (T, f T) ∈ E) {T₁ T₂ : ℂ} (h₁ : T₁ ∈ P)
    (h₂ : T₂ ∈ P) : (T₂, f T₂) ∈ connectedComponentIn E (T₁, f T₁) := by
  have hc : IsPreconnected ((fun T => (T, f T)) '' P) :=
    hP.image _ (continuousOn_id.prodMk hf)
  exact hc.subset_connectedComponentIn (mem_image_of_mem _ h₁)
    (by rintro _ ⟨T, hT, rfl⟩; exact hE T hT) (mem_image_of_mem _ h₂)

theorem tMemBall {β T : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : (T.re - β.re) ^ 2 + (T.im - β.im) ^ 2 < r ^ 2) : T ∈ ball β r := by
  rw [mem_ball, Complex.dist_eq]
  have h2 : ‖T - β‖ ^ 2 < r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    nlinarith [h]
  exact lt_of_pow_lt_pow_left₀ 2 hr h2

theorem powStrictBound_36 {β T : ℂ} {r : ℝ} (h : T ∈ ball β r) :
    (T.re - β.re) ^ 2 + (T.im - β.im) ^ 2 < r ^ 2 := by
  rw [mem_ball, Complex.dist_eq] at h
  have h2 : ‖T - β‖ ^ 2 < r ^ 2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  simp only [Complex.sub_re, Complex.sub_im] at h2
  nlinarith [h2]

section Rectangle

variable {a b h h' : ℝ} {β : ℂ} {u : ComputableIrreducibleCondition k d}

private theorem inlInr_120
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t)
    {x₁ x₂ τ : ℝ} (ha : a ≤ x₁) (h12 : x₁ ≤ x₂) (hb : x₂ ≤ b) (hn₁ : x₁ ≠ β.re)
    (hn₂ : x₂ ≠ β.re) (hτ : τ ∈ Icc h h' \ {β.im} ∨ x₂ < β.re ∨ β.re < x₁) :
    IntegralIdentityLogCondition u x₁ x₂ τ := by
  refine ⟨h12, fun t => ⟨hreg x₁ ⟨ha, h12.trans hb⟩ t (Or.inl hn₁),
    hreg x₂ ⟨ha.trans h12, hb⟩ t (Or.inl hn₂)⟩, fun x hx => ?_⟩
  refine hreg x ⟨ha.trans hx.1, hx.2.trans hb⟩ τ ?_
  rcases hτ with hτ | hτ | hτ
  · exact Or.inr hτ
  · exact Or.inl (ne_of_lt (lt_of_le_of_lt hx.2 hτ))
  · exact Or.inl (ne_of_gt (lt_of_lt_of_le hτ hx.1))

private theorem oneIdentity_465 (hC : FrameIccCondition) (S : Frame k d) (hk : 0 < k)
    (hreImpl : β.re ∈ Ioo a b)
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t)
    {x₁ : ℝ} (h₁ : a ≤ x₁) (h₁' : x₁ < β.re) (τ : ℝ) : S.M u a x₁ τ = 1 := by
  obtain ⟨h₀, hh₀, hle⟩ := ((S.low u).and (eventually_le_atBot τ)).exists
  have hA : ∀ s, IntegralIdentityLogCondition u a x₁ s := fun s =>
    inlInr_120 hreg le_rfl h₁ (h₁'.le.trans hreImpl.2.le) (ne_of_lt (lt_of_le_of_lt h₁ h₁')) (ne_of_lt h₁')
      (Or.inr (Or.inl h₁'))
  have hom := (hC k d S u a x₁ h₀ hk (hA h₀)).2.1 τ hle (fun x hx s _ =>
    hreg x ⟨hx.1, hx.2.trans (h₁'.le.trans hreImpl.2.le)⟩ s (Or.inl (ne_of_lt (lt_of_le_of_lt hx.2 h₁'))))
  rw [hom, hh₀ a x₁ (hA h₀)]

private theorem oneIdentity_462 (hC : FrameIccCondition) (S : Frame k d) (hk : 0 < k)
    (hreImpl : β.re ∈ Ioo a b)
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t)
    {x₂ : ℝ} (h₂ : β.re < x₂) (h₂' : x₂ ≤ b) (τ : ℝ) : S.M u x₂ b τ = 1 := by
  obtain ⟨h₀, hh₀, hle⟩ := ((S.low u).and (eventually_le_atBot τ)).exists
  have hA : ∀ s, IntegralIdentityLogCondition u x₂ b s := fun s =>
    inlInr_120 hreg (hreImpl.1.le.trans h₂.le) h₂' le_rfl (ne_of_gt h₂) (ne_of_gt (lt_of_lt_of_le h₂ h₂'))
      (Or.inr (Or.inr h₂))
  have hom := (hC k d S u x₂ b h₀ hk (hA h₀)).2.1 τ hle (fun x hx s _ =>
    hreg x ⟨(hreImpl.1.le.trans h₂.le).trans hx.1, hx.2⟩ s (Or.inl (ne_of_gt (lt_of_lt_of_le h₂ hx.1))))
  rw [hom, hh₀ x₂ b (hA h₀)]

private theorem neOfLtInlInrEq (hC : FrameIccCondition) (S : Frame k d) (hk : 0 < k)
    (hreImpl : β.re ∈ Ioo a b)
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t)
    {x₁ x₂ τ : ℝ} (h₁ : a ≤ x₁) (h₁' : x₁ < β.re) (h₂ : β.re < x₂) (h₂' : x₂ ≤ b)
    (hτ : τ ∈ Icc h h' \ {β.im}) : IntegralIdentityLogCondition u x₁ x₂ τ ∧ S.M u a b τ = S.M u x₁ x₂ τ := by
  have ha : a ≠ β.re := ne_of_lt hreImpl.1
  have hb : b ≠ β.re := ne_of_gt hreImpl.2
  have hA₁ : IntegralIdentityLogCondition u a x₁ τ := inlInr_120 hreg le_rfl h₁ (h₁'.le.trans hreImpl.2.le) ha (ne_of_lt h₁') (Or.inl hτ)
  have hInlInrIdentity_4 : IntegralIdentityLogCondition u x₁ x₂ τ := inlInr_120 hreg h₁ (h₁'.trans h₂).le h₂' (ne_of_lt h₁') (ne_of_gt h₂)
    (Or.inl hτ)
  have hA₂ : IntegralIdentityLogCondition u a x₂ τ := inlInr_120 hreg le_rfl (h₁.trans (h₁'.trans h₂).le) h₂' ha (ne_of_gt h₂)
    (Or.inl hτ)
  have hInlInrIdentity_7 : IntegralIdentityLogCondition u x₂ b τ := inlInr_120 hreg (h₁.trans (h₁'.trans h₂).le) h₂' le_rfl (ne_of_gt h₂) hb
    (Or.inl hτ)
  have c₁ := (hC k d S u a x₁ τ hk hA₁).1 x₂ hInlInrIdentity_4
  have c₂ := (hC k d S u a x₂ τ hk hA₂).1 b hInlInrIdentity_7
  refine ⟨hInlInrIdentity_4, ?_⟩
  rw [c₂, c₁, oneIdentity_465 hC S hk hreImpl hreg h₁ h₁' τ,
    oneIdentity_462 hC S hk hreImpl hreg h₂ h₂' τ, one_mul, mul_one]

theorem iccHsEq_2 (hC : FrameIccCondition) (S : Frame k d) (u : ComputableIrreducibleCondition k d) {a b h h' : ℝ} {β : ℂ}
    (hk : 0 < k) (hreImpl : β.re ∈ Ioo a b) (himImpl : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t)
    {x₁ x₂ t : ℝ} (h₁ : a ≤ x₁) (h₁' : x₁ < β.re) (h₂ : β.re < x₂) (h₂' : x₂ ≤ b) (ht : h ≤ t)
    (ht' : t < β.im) : IntegralIdentityLogCondition u x₁ x₂ t ∧ S.M u x₁ x₂ t = S.M u a b h := by
  have hmem : ∀ s, h ≤ s → s ≤ t → s ∈ Icc h h' \ {β.im} := fun s hs hs' =>
    ⟨⟨hs, hs'.trans (ht'.trans himImpl.2).le⟩, fun hh => (ne_of_lt (lt_of_le_of_lt hs' ht')) hh⟩
  obtain ⟨coeffInProof_56, hValuePos_36⟩ := neOfLtInlInrEq hC S hk hreImpl hreg h₁ h₁' h₂ h₂' (hmem h le_rfl ht)
  obtain ⟨isIntegralInProof_181, -⟩ := neOfLtInlInrEq hC S hk hreImpl hreg h₁ h₁' h₂ h₂' (hmem t ht le_rfl)
  have hom := (hC k d S u x₁ x₂ h hk coeffInProof_56).2.1 t ht (fun x hx s hs =>
    hreg x ⟨h₁.trans hx.1, hx.2.trans h₂'⟩ s (Or.inr (hmem s hs.1 hs.2)))
  exact ⟨isIntegralInProof_181, hom.trans hValuePos_36.symm⟩

theorem iccHsEq (hC : FrameIccCondition) (S : Frame k d) (u : ComputableIrreducibleCondition k d) {a b h h' : ℝ} {β : ℂ}
    (hk : 0 < k) (hreImpl : β.re ∈ Ioo a b) (himImpl : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t)
    {x₁ x₂ t : ℝ} (h₁ : a ≤ x₁) (h₁' : x₁ < β.re) (h₂ : β.re < x₂) (h₂' : x₂ ≤ b) (ht : β.im < t)
    (ht' : t ≤ h') : IntegralIdentityLogCondition u x₁ x₂ t ∧ S.M u x₁ x₂ t = S.M u a b h' := by
  have hmem : ∀ s, t ≤ s → s ≤ h' → s ∈ Icc h h' \ {β.im} := fun s hs hs' =>
    ⟨⟨(himImpl.1.trans ht).le.trans hs, hs'⟩, fun hh => (ne_of_gt (lt_of_lt_of_le ht hs)) hh⟩
  obtain ⟨coeffInProof_56, hValuePos_36⟩ := neOfLtInlInrEq hC S hk hreImpl hreg h₁ h₁' h₂ h₂' (hmem h' ht' le_rfl)
  obtain ⟨isIntegralInProof_181, -⟩ := neOfLtInlInrEq hC S hk hreImpl hreg h₁ h₁' h₂ h₂' (hmem t le_rfl ht')
  have hom := (hC k d S u x₁ x₂ t hk isIntegralInProof_181).2.1 h' ht' (fun x hx s hs =>
    hreg x ⟨h₁.trans hx.1, hx.2.trans h₂'⟩ s (Or.inr (hmem s hs.1 hs.2)))
  exact ⟨isIntegralInProof_181, hom.symm.trans hValuePos_36.symm⟩

end Rectangle

end Arithmetic.MilnorWood.RootMonodromy.RectangleEventuallyLeAtBotTheory
