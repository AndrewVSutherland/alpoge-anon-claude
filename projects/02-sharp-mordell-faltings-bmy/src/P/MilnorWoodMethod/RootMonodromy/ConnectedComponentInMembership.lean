import P.MilnorWoodMethod.RootMonodromy.IccHsEq

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.RootMonodromy.OrderPresentedGroupTheory_2

open RectangleEventuallyLeAtBotTheory

variable {k d : ℕ}

private theorem xIdentity_139 {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x := by simp

private theorem continuousGt_15 (τ : ℝ) : Continuous fun y : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun y : ℝ => (⟨y, τ⟩ : ℂ)) = fun y : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext y; apply Complex.ext <;> simp
  rw [this]
  exact Complex.continuous_ofReal.add continuous_const

private theorem continuousGt_17 (y : ℝ) : Continuous fun τ : ℝ => (⟨y, τ⟩ : ℂ) := by
  have : (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) = fun τ : ℝ => ((y : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
    funext τ; apply Complex.ext <;> simp
  rw [this]
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private theorem ballMembership_6 {β : ℂ} {r ε s y τ : ℝ} (hr : 0 ≤ r) (hPowStrictBound_2 : ε ^ 2 + s ^ 2 < r ^ 2)
    (hy : |y - β.re| ≤ ε) (hτ : |τ - β.im| ≤ s) : (⟨y, τ⟩ : ℂ) ∈ ball β r := by
  apply tMemBall hr
  have h1 : (y - β.re) ^ 2 ≤ ε ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h2 : (τ - β.im) ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
  show (y - β.re) ^ 2 + (τ - β.im) ^ 2 < r ^ 2
  linarith

private theorem subLtPow_3 {β : ℂ} {r x t : ℝ} (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) :
    ∃ s, |t - β.im| < s ∧ (x - β.re) ^ 2 + s ^ 2 < r ^ 2 := by
  have h : (x - β.re) ^ 2 + (t - β.im) ^ 2 < r ^ 2 := powStrictBound_36 hT
  have h' : |t - β.im| < √(r ^ 2 - (x - β.re) ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith
  obtain ⟨s, hs1, hs2Impl⟩ := exists_between h'
  refine ⟨s, hs1, ?_⟩
  have hs0 : 0 ≤ s := (abs_nonneg _).trans hs1.le
  have := (Real.lt_sqrt hs0).mp hs2Impl
  linarith

private theorem inductionOnRefl {α : Type*} {R : α → α → Prop} (hR : Equivalence R) (σ : Equiv.Perm α)
    (hstepImpl : ∀ i, R i (σ i)) {i i' : α} (h : σ.SameCycle i i') : R i i' := by
  obtain ⟨n, rfl⟩ := h
  induction n using Int.induction_on with
  | zero => simpa using hR.refl i
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact hR.trans ih (hstepImpl _)
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have := hstepImpl (σ⁻¹ ((σ ^ (-(n : ℤ))) i))
    rw [xIdentity_139] at this
    exact hR.trans ih (hR.symm this)

private theorem ballMembership_9 {u : ComputableIrreducibleCondition k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t)
    (prodMulDistribHprod : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {T y : ℂ} (hT : T ∈ ball β r)
    (hNeInProof : T ≠ β) (hy : (u.F T).IsRoot y) : (T, y) ∈ u.aevalEqAlgebraMap (ball β r \ {β}) := by
  refine ⟨⟨hT, hNeInProof⟩, ?_, hy⟩
  obtain ⟨hreImpl, himImpl⟩ := prodMulDistribHprod T hT
  have := hreg T.re (Ioo_subset_Icc_self hreImpl) T.im (by
    by_cases hx : T.re = β.re
    · exact Or.inr ⟨Ioo_subset_Icc_self himImpl, fun hi => hNeInProof (Complex.ext hx hi)⟩
    · exact Or.inl hx)
  simpa [CoeffEvalCondition] using this

private theorem connectedComponentInIdentity_5 (S : Frame k d) {u : ComputableIrreducibleCondition k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t)
    (prodMulDistribHprod : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {y τ₁ τ₂ : ℝ} (hy : y ≠ β.re)
    (hτ : τ₁ ≤ τ₂) (icc_28 : ∀ τ ∈ Icc τ₁ τ₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (⟨y, τ₁⟩, S.Y i (u, y, τ₁)) =
      connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (⟨y, τ₂⟩, S.Y i (u, y, τ₂)) := by
  have hIccEqIooSubsetIccSelf : y ∈ Icc a b := Ioo_subset_Icc_self (prodMulDistribHprod _ (icc_28 τ₁ ⟨le_rfl, hτ⟩)).1
  have hl : ∀ t, CoeffEvalCondition u y t := fun t => hreg y hIccEqIooSubsetIccSelf t (Or.inl hy)
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) :=
    isPreconnected_Icc.image _ (continuousGt_17 y).continuousOn
  have hc : ContinuousOn (fun T : ℂ => S.Y i (u, T.re, T.im)) ((fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂) := by
    rintro _ ⟨τ, -, rfl⟩
    exact (continuousAtGt_4 S u (T := ⟨y, τ⟩) hl i).continuousWithinAt
  have hm : ∀ T ∈ (fun τ : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc τ₁ τ₂,
      (T, S.Y i (u, T.re, T.im)) ∈ u.aevalEqAlgebraMap (ball β r \ {β}) := by
    rintro _ ⟨τ, hτ', rfl⟩
    exact ballMembership_9 hreg prodMulDistribHprod (icc_28 τ hτ') (fun he => hy (congrArg Complex.re he)) (isRootInProof S u hl i)
  exact connectedComponentInMembership_2 hP hc hm ⟨τ₁, ⟨le_rfl, hτ⟩, rfl⟩ ⟨τ₂, ⟨hτ, le_rfl⟩, rfl⟩

private theorem connectedComponentInIdentity_3 (S : Frame k d) {u : ComputableIrreducibleCondition k d} {a b h h' r : ℝ} {β : ℂ}
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t)
    (prodMulDistribHprod : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x₁ x₂ τ : ℝ} (hadm : IntegralIdentityLogCondition u x₁ x₂ τ)
    (hτ : τ ≠ β.im) (icc_28 : ∀ y ∈ Icc x₁ x₂, (⟨y, τ⟩ : ℂ) ∈ ball β r) (i : Fin k) :
    connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (⟨x₁, τ⟩, S.Y i (u, x₁, τ)) =
      connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (⟨x₂, τ⟩, S.Y (S.M u x₁ x₂ τ i) (u, x₂, τ)) := by
  obtain ⟨η, hη, oneLeExpExp, h₁, h₂⟩ := S.cross u x₁ x₂ τ i hadm
  apply connectedComponentIn_eq
  have hP : IsPreconnected ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    isPreconnected_Icc.image _ (continuousGt_15 τ).continuousOn
  have hc : ContinuousOn (fun T : ℂ => η T.re) ((fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂) :=
    hη.comp Complex.continuous_re.continuousOn (by rintro _ ⟨y, hy, rfl⟩; exact hy)
  have hm : ∀ T ∈ (fun y : ℝ => (⟨y, τ⟩ : ℂ)) '' Icc x₁ x₂,
      (T, η T.re) ∈ u.aevalEqAlgebraMap (ball β r \ {β}) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ballMembership_9 hreg prodMulDistribHprod (icc_28 y hy) (fun he => hτ (congrArg Complex.im he)) (oneLeExpExp y hy)
  have key : ((⟨x₂, τ⟩ : ℂ), η x₂) ∈ connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (⟨x₁, τ⟩, η x₁) :=
    connectedComponentInMembership_2 hP hc hm ⟨x₁, ⟨le_rfl, hadm.1⟩, rfl⟩ ⟨x₂, ⟨hadm.1, le_rfl⟩, rfl⟩
  rw [h₁, h₂] at key
  exact key

theorem connectedComponentInMembership_3 (hC : FrameIccCondition) (S : Frame k d)
    (u : ComputableIrreducibleCondition k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (hreImpl : β.re ∈ Ioo a b)
    (himImpl : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t)
    (prodMulDistribHprod : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : x < β.re)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : ((S.M u a b h)⁻¹ * S.M u a b h').SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, htsImpl, hPowStrictBound_2⟩ := subLtPow_3 hT
  have hs : 0 < s := (abs_nonneg _).trans_lt htsImpl
  have ht := abs_lt.mp htsImpl
  set x₂ := 2 * β.re - x with hx₂
  have hmem : ∀ y ∈ Icc x x₂, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => ballMembership_6 (ε := β.re - x) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := prodMulDistribHprod _ (hmem x ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := prodMulDistribHprod _ (hmem x₂ ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := iccHsEq_2 hC S u hk hreImpl himImpl hreg (x₁ := x) (x₂ := x₂) (t := β.im - s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := iccHsEq hC S u hk hreImpl himImpl hreg (x₁ := x) (x₂ := x₂) (t := β.im + s)
    hb1.1.1.le hx (by linarith) hb2.1.2.le (by linarith) hb2.2.2.le
  have hxneImpl : x ≠ β.re := hx.ne
  have hConnectedComponentIn : x₂ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β}))
        (⟨x, t⟩, S.Y (((S.M u a b h')⁻¹ * S.M u a b h) i) (u, x, t)) := by
    intro i
    have e1 := connectedComponentInIdentity_5 S hreg prodMulDistribHprod hxneImpl (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := connectedComponentInIdentity_3 S hreg prodMulDistribHprod hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) i
    rw [hM₁] at e2
    have e3Impl := connectedComponentInIdentity_5 S hreg prodMulDistribHprod hConnectedComponentIn (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₂ ⟨by linarith, le_rfl⟩ τ hτ) (S.M u a b h i)
    have e4 := connectedComponentInIdentity_3 S hreg prodMulDistribHprod hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [hM₂, xIdentity_139] at e4
    have e5 := connectedComponentInIdentity_5 S hreg prodMulDistribHprod hxneImpl (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨le_rfl, by linarith⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      ((S.M u a b h')⁻¹ (S.M u a b h i))
    rw [← e1, e2, e3Impl, ← e4, ← e5]
    rfl
  have hj' : ((S.M u a b h')⁻¹ * S.M u a b h).SameCycle j j' := by
    rw [← Equiv.Perm.sameCycle_inv, mul_inv_rev, inv_inv]; exact hj
  have hR := inductionOnRefl (R := fun i i' => connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj'
  have hl : ∀ τ, CoeffEvalCondition u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb1.1) τ (Or.inl hxneImpl)
  rw [hR]
  exact mem_connectedComponentIn (ballMembership_9 hreg prodMulDistribHprod hT (fun he => hxneImpl (congrArg Complex.re he))
    (isRootInProof S u hl j'))

theorem connectedComponentInMembership_5 (hC : FrameIccCondition) (S : Frame k d)
    (u : ComputableIrreducibleCondition k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (hreImpl : β.re ∈ Ioo a b)
    (himImpl : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t)
    (prodMulDistribHprod : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') {x t : ℝ} (hx : β.re < x)
    (hT : (⟨x, t⟩ : ℂ) ∈ ball β r) {j j' : Fin k}
    (hj : (S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j') :
    (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t)) := by
  have hr : 0 ≤ r := (dist_nonneg.trans_lt (mem_ball.mp hT)).le
  obtain ⟨s, htsImpl, hPowStrictBound_2⟩ := subLtPow_3 hT
  have hs : 0 < s := (abs_nonneg _).trans_lt htsImpl
  have ht := abs_lt.mp htsImpl
  set x₁ := 2 * β.re - x with hx₁
  have hmem : ∀ y ∈ Icc x₁ x, ∀ τ ∈ Icc (β.im - s) (β.im + s), (⟨y, τ⟩ : ℂ) ∈ ball β r :=
    fun y hy τ hτ => ballMembership_6 (ε := x - β.re) (s := s) hr (by nlinarith)
      (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hb1 := prodMulDistribHprod _ (hmem x₁ ⟨le_rfl, by linarith⟩ (β.im - s) ⟨le_rfl, by linarith⟩)
  have hb2 := prodMulDistribHprod _ (hmem x ⟨by linarith, le_rfl⟩ (β.im + s) ⟨by linarith, le_rfl⟩)
  obtain ⟨hadm₁, hM₁⟩ := iccHsEq_2 hC S u hk hreImpl himImpl hreg (x₁ := x₁) (x₂ := x) (t := β.im - s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le hb1.2.1.le (by linarith)
  obtain ⟨hadm₂, hM₂⟩ := iccHsEq hC S u hk hreImpl himImpl hreg (x₁ := x₁) (x₂ := x) (t := β.im + s)
    hb1.1.1.le (by linarith) hx hb2.1.2.le (by linarith) hb2.2.2.le
  have hxneImpl : x ≠ β.re := hx.ne'
  have hConnectedComponentIn_3 : x₁ ≠ β.re := by linarith
  have step : ∀ i, connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (⟨x, t⟩, S.Y i (u, x, t)) =
      connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β}))
        (⟨x, t⟩, S.Y ((S.M u a b h' * (S.M u a b h)⁻¹) i) (u, x, t)) := by
    intro i
    have e1 := connectedComponentInIdentity_5 S hreg prodMulDistribHprod hxneImpl (τ₁ := β.im - s) (τ₂ := t) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨hτ.1, by linarith [hτ.2]⟩) i
    have e2 := connectedComponentInIdentity_3 S hreg prodMulDistribHprod hadm₁ (by linarith)
      (fun y hy => hmem y hy _ ⟨le_rfl, by linarith⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₁, xIdentity_139] at e2
    have e3Impl := connectedComponentInIdentity_5 S hreg prodMulDistribHprod hConnectedComponentIn_3 (τ₁ := β.im - s) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x₁ ⟨le_rfl, by linarith⟩ τ hτ) ((S.M u a b h)⁻¹ i)
    have e4 := connectedComponentInIdentity_3 S hreg prodMulDistribHprod hadm₂ (by linarith)
      (fun y hy => hmem y hy _ ⟨by linarith, le_rfl⟩) ((S.M u a b h)⁻¹ i)
    rw [hM₂] at e4
    have e5 := connectedComponentInIdentity_5 S hreg prodMulDistribHprod hxneImpl (τ₁ := t) (τ₂ := β.im + s) (by linarith)
      (fun τ hτ => hmem x ⟨by linarith, le_rfl⟩ τ ⟨by linarith [hτ.1], hτ.2⟩)
      (S.M u a b h' ((S.M u a b h)⁻¹ i))
    rw [← e1, ← e2, e3Impl, e4, ← e5]
    rfl
  have hR := inductionOnRefl (R := fun i i' => connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β}))
      (⟨x, t⟩, S.Y i (u, x, t)) = connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (⟨x, t⟩, S.Y i' (u, x, t)))
    ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ _ step hj
  have hl : ∀ τ, CoeffEvalCondition u x τ := fun τ => hreg x (Ioo_subset_Icc_self hb2.1) τ (Or.inl hxneImpl)
  rw [hR]
  exact mem_connectedComponentIn (ballMembership_9 hreg prodMulDistribHprod hT (fun he => hxneImpl (congrArg Complex.re he))
    (isRootInProof S u hl j'))

end Arithmetic.MilnorWood.RootMonodromy.OrderPresentedGroupTheory_2
