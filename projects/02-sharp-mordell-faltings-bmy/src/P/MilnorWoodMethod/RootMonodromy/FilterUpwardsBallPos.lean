import P.MilnorWoodMethod.RootMonodromy.BirationalData
import P.MilnorWoodMethod.RootMonodromy.SecContinuousWithinAtId
import P.MilnorWoodMethod.RootMonodromy.IccHsEq
import P.MilnorWoodMethod.RootMonodromy.ConnectedComponentInMembership
import P.MilnorWoodMethod.RootMonodromy.CardIdentity

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.RootMonodromy

open RectangleEventuallyLeAtBotTheory ContinuousWithinAtIdDomRestrictTheory

variable {k d : ℕ}

private def BallContinuousOnCondition (S : Frame k d) (u : ComputableIrreducibleCondition k d) (a b h h' r : ℝ) (β : ℂ) (z : ℂ × ℂ)
    (q : Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) : Prop :=
  ∃ ε > 0, ball z.1 ε ⊆ ball β r \ {β} ∧ ∃ g : ℂ → ℂ, ContinuousOn g (ball z.1 ε) ∧ g z.1 = z.2 ∧
    (∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T)) ∧
    (∀ T ∈ ball z.1 ε, β.re < T.re → ∃ j, g T = S.Y j (u, T.re, T.im) ∧ Quot.mk _ j = q) ∧
    (∀ T ∈ ball z.1 ε, T.re < β.re →
      ∃ i, g T = S.Y i (u, T.re, T.im) ∧ Quot.mk _ (S.M u a b h i) = q)

private theorem cardIdentity_202 (hP : TopBotFinrankBoundBotData) (hC : FrameIccCondition) (S : Frame k d)
    (u : ComputableIrreducibleCondition k d) {a b h h' r : ℝ} {β : ℂ} (hk : 0 < k) (hreImpl : β.re ∈ Ioo a b)
    (himImpl : β.im ∈ Ioo h h')
    (hreg : ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → CoeffEvalCondition u x t) (hr : 0 < r)
    (prodMulDistribHprod : ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h') :
    Nat.card (ConnectedComponents (u.aevalEqAlgebraMap (ball β r \ {β}))) =
      Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w) := by
  classical
  set E := u.aevalEqAlgebraMap (ball β r \ {β}) with hE
  set Q := Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w with hQ
  have hPolynomialMembership : ∀ z, z ∈ E ↔ z.1 ∈ ball β r \ {β} ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2 :=
    fun z => Iff.rfl
  have hIccEqIco : ∀ T ∈ ball β r, T.re ∈ Icc a b := fun T hT => Ioo_subset_Icc_self (prodMulDistribHprod T hT).1
  have hLogBound_36 : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ t, CoeffEvalCondition u T.re t :=
    fun T hT hNeInProof t => hreg _ (hIccEqIco T hT) t (Or.inl hNeInProof)
  have hsep : ∀ T ∈ ball β r \ {β}, (u.F T).Separable := by
    rintro T ⟨hT, hPowBound_72⟩
    have aMemB : T.re ≠ β.re ∨ T.im ∈ Icc h h' \ {β.im} := by
      by_cases hByIdentity_7 : T.re = β.re
      · exact Or.inr ⟨Ioo_subset_Icc_self (prodMulDistribHprod T hT).2, fun hOneBound_46 => hPowBound_72 (Complex.ext hByIdentity_7 hOneBound_46)⟩
      · exact Or.inl hByIdentity_7
    simpa [CoeffEvalCondition] using hreg _ (hIccEqIco T hT) T.im aMemB
  have hMemSingletonIffIdentity : ∀ T : ℂ, T.re ≠ β.re → T ∉ ({β} : Set ℂ) := fun T hNeInProof hT => hNeInProof (by rw [mem_singleton_iff.mp hT])
  have oneLeExpExp : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (u.F T).IsRoot (S.Y j (u, T.re, T.im)) :=
    fun T hT hNeInProof j => by simpa using isRootInProof S u (hLogBound_36 T hT hNeInProof) (t := T.im) j
  have hmemE : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j, (T, S.Y j (u, T.re, T.im)) ∈ E :=
    fun T hT hNeInProof j => (hPolynomialMembership _).2 ⟨⟨hT, hMemSingletonIffIdentity T hNeInProof⟩, hsep T ⟨hT, hMemSingletonIffIdentity T hNeInProof⟩, oneLeExpExp T hT hNeInProof j⟩
  have hlabel : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ y, (u.F T).IsRoot y →
      ∃ j, S.Y j (u, T.re, T.im) = y :=
    fun T hT hNeInProof y hy => yIdentity_44 S u (hLogBound_36 T hT hNeInProof) (by simpa using hy)
  have hinj : ∀ T ∈ ball β r, T.re ≠ β.re → ∀ j j',
      S.Y j (u, T.re, T.im) = S.Y j' (u, T.re, T.im) → j = j' :=
    fun T hT hNeInProof j j' hjj => jIdentity_8 S u (hLogBound_36 T hT hNeInProof) hjj
  have hBall_13 : ∀ (P : Set ℂ), P ⊆ ball β r → (∀ T ∈ P, T.re ≠ β.re) → ∀ j,
      ContinuousOn (fun T : ℂ => S.Y j (u, T.re, T.im)) P :=
    fun P hP' hNeInProof j T hT => (continuousAtGt_4 S u (hLogBound_36 T (hP' hT) (hNeInProof T hT)) j).continuousWithinAt
  have hSubEqBy_3 : ∀ T T' : ℂ, |T'.re - T.re| ≤ dist T' T := fun T T' => by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hsq : ∀ (c : ℂ) (x t ε : ℝ), 0 < ε → |x - c.re| < ε → t = c.im → (⟨x, t⟩ : ℂ) ∈ ball c ε := by
    intro c x t ε hε hx ht
    apply tMemBall hε.le
    simp only [ht, sub_self]
    nlinarith [abs_nonneg (x - c.re), sq_abs (x - c.re)]
  have hContinuousIdentity_17 : ∀ c : ℝ, Continuous (fun x : ℝ => (⟨x, c⟩ : ℂ)) := fun c => by
    have : (fun x : ℝ => (⟨x, c⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (c : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have hSubsetAdjoinIdentity_6 : ∀ T ∈ ball β r, β.re < T.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, β.re < T'.re := by
    intro T hT hlt
    refine ⟨min (T.re - β.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have hByIdentity_7 : ∀ T' ∈ ball T (min (T.re - β.re) (r - dist T β)), β.re < T'.re := by
      intro T' hT'
      have h1 := hSubEqBy_3 T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).2
      linarith
    refine ⟨fun T' hT' => ⟨?_, hMemSingletonIffIdentity T' (hByIdentity_7 T' hT').ne'⟩, hByIdentity_7⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have hBall_3 : ∀ T ∈ ball β r, T.re < β.re →
      ∃ ε > 0, ball T ε ⊆ ball β r \ {β} ∧ ∀ T' ∈ ball T ε, T'.re < β.re := by
    intro T hT hlt
    refine ⟨min (β.re - T.re) (r - dist T β), lt_min (by linarith) (by linarith [mem_ball.mp hT]), ?_⟩
    have hByIdentity_7 : ∀ T' ∈ ball T (min (β.re - T.re) (r - dist T β)), T'.re < β.re := by
      intro T' hT'
      have h1 := hSubEqBy_3 T T'
      have h2 := (mem_ball.mp hT').trans_le (min_le_left _ _)
      have := (abs_sub_lt_iff.mp (h1.trans_lt h2)).1
      linarith
    refine ⟨fun T' hT' => ⟨?_, hMemSingletonIffIdentity T' (hByIdentity_7 T' hT').ne⟩, hByIdentity_7⟩
    have h2 := (mem_ball.mp hT').trans_le (min_le_right _ _)
    exact mem_ball.mpr (by linarith [dist_triangle T' T β])
  have hBall_10 : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      BallContinuousOnCondition S u a b h h' r β (T, S.Y j (u, T.re, T.im)) (Quot.mk _ j) := by
    intro T hT hlt j
    obtain ⟨ε, hε, hB, hR⟩ := hSubsetAdjoinIdentity_6 T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y j (u, T'.re, T'.im),
      hBall_13 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hR T' hT').ne') j, rfl,
      fun T' hT' => oneLeExpExp T' (hB hT').1 (hR T' hT').ne' j, fun T' _ _ => ⟨j, rfl, rfl⟩,
      fun T' hT' hlt' => absurd (hR T' hT') (not_lt.mpr hlt'.le)⟩
  have hBall_14 : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      BallContinuousOnCondition S u a b h h' r β (T, S.Y i (u, T.re, T.im)) (Quot.mk _ (S.M u a b h i)) := by
    intro T hT hlt i
    obtain ⟨ε, hε, hB, hL⟩ := hBall_3 T hT hlt
    refine ⟨ε, hε, hB, fun T' => S.Y i (u, T'.re, T'.im),
      hBall_13 _ (fun T' hT' => (hB hT').1) (fun T' hT' => (hL T' hT').ne) i, rfl,
      fun T' hT' => oneLeExpExp T' (hB hT').1 (hL T' hT').ne i,
      fun T' hT' hlt' => absurd (hL T' hT') (not_lt.mpr hlt'.le), fun T' _ _ => ⟨i, rfl, rfl⟩⟩
  have hball : ∀ T ∈ ball β r \ {β}, ∃ ε > 0, ball T ε ⊆ ball β r \ {β} := fun T hT =>
    Metric.isOpen_iff.mp (isOpen_ball.sdiff isClosed_singleton) T hT
  have hE1 : ∀ z ∈ E, ∃ q, BallContinuousOnCondition S u a b h h' r β z q := by
    intro z hz
    obtain ⟨⟨hBBound_8, hQuot_14⟩, hzs, hzr⟩ := (hPolynomialMembership z).1 hz
    rcases lt_trichotomy z.1.re β.re with hl | heq | hg
    · obtain ⟨i, hi⟩ := hlabel z.1 hBBound_8 hl.ne z.2 hzr
      have := hBall_14 z.1 hBBound_8 hl i
      rw [hi] at this
      exact ⟨_, this⟩
    swap
    · obtain ⟨j, hj⟩ := hlabel z.1 hBBound_8 hg.ne' z.2 hzr
      have := hBall_10 z.1 hBBound_8 hg j
      rw [hj] at this
      exact ⟨_, this⟩
    obtain ⟨g, ε₀, hε₀, hgcImpl, hgzImpl, hgr, -⟩ := existsContinuousOnBall hP hk u hzs hzr
    obtain ⟨ε₁, hε₁, hB₁⟩ := hball z.1 ⟨hBBound_8, hQuot_14⟩
    set ε := min ε₀ ε₁ with univErase_21
    have hε : 0 < ε := lt_min hε₀ hε₁
    have hBallEqBallSubsetBall_2 : ball z.1 ε ⊆ ball β r \ {β} := (ball_subset_ball (min_le_right _ _)).trans hB₁
    have hBallEqBallSubsetBall_5 : ball z.1 ε ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_left _ _)
    have hContinuousOnEqMono : ContinuousOn g (ball z.1 ε) := hgcImpl.mono hBallEqBallSubsetBall_5
    have hIsRootIdentity_2 : ∀ T ∈ ball z.1 ε, (u.F T).IsRoot (g T) := fun T hT => hgr T (hBallEqBallSubsetBall_5 hT)
    have hSeparableIdentity_5 : ∀ T ∈ ball z.1 ε, (u.F T).Separable := fun T hT => hsep T (hBallEqBallSubsetBall_2 hT)
    set FlipClosedCondition : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩ with hTR
    set leRflLtPowSelf : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩ with hAddOrderOfEqN
    have hBallEqAddSubCancelLeft : FlipClosedCondition ∈ ball z.1 ε := hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
    have hBallIdentity_15 : leRflLtPowSelf ∈ ball z.1 ε := hsq _ _ _ _ hε
      (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith) rfl
    have hQuot_5 : β.re < FlipClosedCondition.re := by simp only [hTR]; linarith
    have hQuot_10 : leRflLtPowSelf.re < β.re := by simp only [hAddOrderOfEqN]; linarith
    set ballInProof_16 := ball z.1 ε ∩ {T : ℂ | β.re < T.re}
    set SubalgebraMatrixCondition_2 := ball z.1 ε ∩ {T : ℂ | T.re < β.re}
    have hIsPreconnectedEqConvexBall_2 : IsPreconnected ballInProof_16 := ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    have hIsPreconnectedEqConvexBall_3 : IsPreconnected SubalgebraMatrixCondition_2 := ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
    obtain ⟨j, hj⟩ := hlabel FlipClosedCondition (hBallEqBallSubsetBall_2 hBallEqAddSubCancelLeft).1 hQuot_5.ne' (g FlipClosedCondition) (hIsRootIdentity_2 FlipClosedCondition hBallEqAddSubCancelLeft)
    obtain ⟨i, hi⟩ := hlabel leRflLtPowSelf (hBallEqBallSubsetBall_2 hBallIdentity_15).1 hQuot_10.ne (g leRflLtPowSelf) (hIsRootIdentity_2 leRflLtPowSelf hBallIdentity_15)
    have hAevalIdentity_18 : EqOn g (fun T : ℂ => S.Y j (u, T.re, T.im)) ballInProof_16 :=
      eqOnInProof_3 hP hk u hIsPreconnectedEqConvexBall_2 (fun T hT => hSeparableIdentity_5 T hT.1) (hContinuousOnEqMono.mono inter_subset_left)
        (hBall_13 _ (fun T hT => (hBallEqBallSubsetBall_2 hT.1).1) (fun T hT => hT.2.ne') j) (fun T hT => hIsRootIdentity_2 T hT.1)
        (fun T hT => oneLeExpExp T (hBallEqBallSubsetBall_2 hT.1).1 hT.2.ne' j) ⟨hBallEqAddSubCancelLeft, hQuot_5⟩ hj.symm
    have hLamIdentity_4 : EqOn g (fun T : ℂ => S.Y i (u, T.re, T.im)) SubalgebraMatrixCondition_2 :=
      eqOnInProof_3 hP hk u hIsPreconnectedEqConvexBall_3 (fun T hT => hSeparableIdentity_5 T hT.1) (hContinuousOnEqMono.mono inter_subset_left)
        (hBall_13 _ (fun T hT => (hBallEqBallSubsetBall_2 hT.1).1) (fun T hT => hT.2.ne) i) (fun T hT => hIsRootIdentity_2 T hT.1)
        (fun T hT => oneLeExpExp T (hBallEqBallSubsetBall_2 hT.1).1 hT.2.ne i) ⟨hBallIdentity_15, hQuot_10⟩ hi.symm
    have hMemSingletonIffDistinct : z.1.im ≠ β.im := fun h' => hQuot_14 (mem_singleton_iff.mpr (Complex.ext heq h'))
    have icc_28 : ∀ (η : ℝ → ℂ), ContinuousOn η (Icc leRflLtPowSelf.re FlipClosedCondition.re) →
        (∀ x ∈ Icc leRflLtPowSelf.re FlipClosedCondition.re, (u.F ⟨x, z.1.im⟩).IsRoot (η x)) → η leRflLtPowSelf.re = g leRflLtPowSelf → η FlipClosedCondition.re = g FlipClosedCondition := by
      intro η hPowerSeriesIdentity_3 hMulEqMulNonneg_4 hη₁
      set HsImpl := (fun x : ℝ => (⟨x, z.1.im⟩ : ℂ)) '' Icc leRflLtPowSelf.re FlipClosedCondition.re
      have hHs : HsImpl ⊆ ball z.1 ε := by
        rintro _ ⟨x, hx, rfl⟩
        refine hsq _ _ _ _ hε (abs_sub_lt_iff.mpr ⟨?_, ?_⟩) rfl
        · have := hx.2; simp only [hTR] at this; linarith
        · have := hx.1; simp only [hAddOrderOfEqN] at this; linarith
      have hHc : IsPreconnected HsImpl := isPreconnected_Icc.image _ (hContinuousIdentity_17 _).continuousOn
      have hEqImpl := eqOnInProof_3 hP hk u hHc (fun T hT => hSeparableIdentity_5 T (hHs hT))
        (hContinuousOnEqMono.mono hHs) (g₂ := fun T => η T.re)
        (hPowerSeriesIdentity_3.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (fun T hT => hIsRootIdentity_2 T (hHs hT)) (by rintro _ ⟨x, hx, rfl⟩; exact hMulEqMulNonneg_4 x hx)
        (T₀ := leRflLtPowSelf) ⟨leRflLtPowSelf.re, left_mem_Icc.mpr (by simp only [hAddOrderOfEqN, hTR]; linarith), rfl⟩ hη₁.symm
      exact (hEqImpl ⟨FlipClosedCondition.re, right_mem_Icc.mpr (by simp only [hAddOrderOfEqN, hTR]; linarith), rfl⟩).symm
    have hQuot_7 := (hBallEqBallSubsetBall_2 hBallEqAddSubCancelLeft).1
    have hQuot_8 := (hBallEqBallSubsetBall_2 hBallIdentity_15).1
    have hq : (Quot.mk _ j : Q) = Quot.mk _ (S.M u a b h i) := by
      rcases lt_or_gt_of_ne hMemSingletonIffDistinct with hlo | hhi
      · obtain ⟨hAdm, hM⟩ := iccHsEq_2 hC S u hk hreImpl himImpl hreg (x₁ := leRflLtPowSelf.re) (x₂ := FlipClosedCondition.re)
          (t := z.1.im) (prodMulDistribHprod leRflLtPowSelf hQuot_8).1.1.le hQuot_10 hQuot_5 (prodMulDistribHprod FlipClosedCondition hQuot_7).1.2.le
          (prodMulDistribHprod z.1 hBBound_8).2.1.le hlo
        obtain ⟨η, hPowerSeriesIdentity_3, hMulEqMulNonneg_4, hη₁, hη₂⟩ := S.cross u leRflLtPowSelf.re FlipClosedCondition.re z.1.im i hAdm
        have e1 : η FlipClosedCondition.re = g FlipClosedCondition := icc_28 η hPowerSeriesIdentity_3 hMulEqMulNonneg_4 (by rw [hη₁]; exact (hLamIdentity_4 ⟨hBallIdentity_15, hQuot_10⟩).symm)
        have e2 : S.Y j (u, FlipClosedCondition.re, FlipClosedCondition.im) = S.Y (S.M u leRflLtPowSelf.re FlipClosedCondition.re z.1.im i) (u, FlipClosedCondition.re, FlipClosedCondition.im) :=
          (hAevalIdentity_18 ⟨hBallEqAddSubCancelLeft, hQuot_5⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj FlipClosedCondition hQuot_7 hQuot_5.ne' _ _ e2, hM]
      · obtain ⟨hAdm, hM⟩ := iccHsEq hC S u hk hreImpl himImpl hreg (x₁ := leRflLtPowSelf.re) (x₂ := FlipClosedCondition.re)
          (t := z.1.im) (prodMulDistribHprod leRflLtPowSelf hQuot_8).1.1.le hQuot_10 hQuot_5 (prodMulDistribHprod FlipClosedCondition hQuot_7).1.2.le
          hhi (prodMulDistribHprod z.1 hBBound_8).2.2.le
        obtain ⟨η, hPowerSeriesIdentity_3, hMulEqMulNonneg_4, hη₁, hη₂⟩ := S.cross u leRflLtPowSelf.re FlipClosedCondition.re z.1.im i hAdm
        have e1 : η FlipClosedCondition.re = g FlipClosedCondition := icc_28 η hPowerSeriesIdentity_3 hMulEqMulNonneg_4 (by rw [hη₁]; exact (hLamIdentity_4 ⟨hBallIdentity_15, hQuot_10⟩).symm)
        have e2 : S.Y j (u, FlipClosedCondition.re, FlipClosedCondition.im) = S.Y (S.M u leRflLtPowSelf.re FlipClosedCondition.re z.1.im i) (u, FlipClosedCondition.re, FlipClosedCondition.im) :=
          (hAevalIdentity_18 ⟨hBallEqAddSubCancelLeft, hQuot_5⟩).symm.trans (e1.symm.trans hη₂)
        rw [hinj FlipClosedCondition hQuot_7 hQuot_5.ne' _ _ e2, hM]
        exact (Quot.sound (by simp)).symm
    refine ⟨Quot.mk _ j, ε, hε, hBallEqBallSubsetBall_2, g, hContinuousOnEqMono, hgzImpl, hIsRootIdentity_2, fun T hT hlt => ⟨j, hAevalIdentity_18 ⟨hT, hlt⟩, rfl⟩,
      fun T hT hlt => ⟨i, hLamIdentity_4 ⟨hT, hlt⟩, hq.symm⟩⟩
  have hE2Impl : ∀ z ∈ E, ∀ q₁ q₂, BallContinuousOnCondition S u a b h h' r β z q₁ → BallContinuousOnCondition S u a b h h' r β z q₂ →
      q₁ = q₂ := by
    intro z hz q₁ q₂ ⟨ε₁, hε₁, hB₁, g₁, hc₁, hz₁, hr₁, hR₁, hL₁⟩ ⟨ε₂, hε₂, hB₂, g₂, hc₂, hz₂, hr₂, hR₂, hL₂⟩
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hs₁ : ball z.1 ε ⊆ ball z.1 ε₁ := ball_subset_ball (min_le_left _ _)
    have hs₂ : ball z.1 ε ⊆ ball z.1 ε₂ := ball_subset_ball (min_le_right _ _)
    have hEqImpl : EqOn g₁ g₂ (ball z.1 ε) :=
      eqOnInProof_3 hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB₁ (hs₁ hT))) (hc₁.mono hs₁) (hc₂.mono hs₂) (fun T hT => hr₁ T (hs₁ hT))
        (fun T hT => hr₂ T (hs₂ hT)) (mem_ball_self hε) (hz₁.trans hz₂.symm)
    by_cases hCardIdentity_37 : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have hAddIdentity_302 : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j₁, e₁, rfl⟩ := hR₁ T (hs₁ hT) hAddIdentity_302
      obtain ⟨j₂, e₂, rfl⟩ := hR₂ T (hs₂ hT) hAddIdentity_302
      rw [hinj T (hB₁ (hs₁ hT)).1 hAddIdentity_302.ne' j₁ j₂ (e₁.symm.trans ((hEqImpl hT).trans e₂))]
    · rw [not_le] at hCardIdentity_37
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have hAddIdentity_302 : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i₁, e₁, rfl⟩ := hL₁ T (hs₁ hT) hAddIdentity_302
      obtain ⟨i₂, e₂, rfl⟩ := hL₂ T (hs₂ hT) hAddIdentity_302
      rw [hinj T (hB₁ (hs₁ hT)).1 hAddIdentity_302.ne i₁ i₂ (e₁.symm.trans ((hEqImpl hT).trans e₂))]
  have hMap_3 : ∀ z ∈ E, ∀ q, BallContinuousOnCondition S u a b h h' r β z q →
      ∀ᶠ z' in 𝓝 z, z' ∈ E → BallContinuousOnCondition S u a b h h' r β z' q := by
    intro z hz q ⟨ε, hε, hB, g, hc, hgzImpl, hr', hR, hL⟩
    obtain ⟨-, hzs, hzr⟩ := (hPolynomialMembership z).1 hz
    obtain ⟨g₀, ε₀, hε₀, hc₀, hz₀, hr₀, minimalPeriodInProof⟩ := existsContinuousOnBall hP hk u hzs hzr
    set δ := min ε ε₀
    have hδ : 0 < δ := lt_min hε hε₀
    have hs : ball z.1 δ ⊆ ball z.1 ε := ball_subset_ball (min_le_left _ _)
    have hs₀ : ball z.1 δ ⊆ ball z.1 ε₀ := ball_subset_ball (min_le_right _ _)
    have hEqImpl : EqOn g g₀ (ball z.1 δ) :=
      eqOnInProof_3 hP hk u (convex_ball _ _).isPreconnected
        (fun T hT => hsep T (hB (hs hT))) (hc.mono hs) (hc₀.mono hs₀) (fun T hT => hr' T (hs hT))
        (fun T hT => hr₀ T (hs₀ hT)) (mem_ball_self hδ) (hgzImpl.trans hz₀.symm)
    have h1 : ∀ᶠ z' in 𝓝 z, z'.1 ∈ ball z.1 δ :=
      (continuous_fst.tendsto z).eventually (ball_mem_nhds z.1 hδ)
    filter_upwards [h1, minimalPeriodInProof] with z' filterUpwardsInProof_10 filterUpwardsInProof_8 filterUpwardsInProof_7
    have hQuot_4 : z'.2 = g z'.1 := (filterUpwardsInProof_8 ((hPolynomialMembership z').1 filterUpwardsInProof_7).2.2).trans (hEqImpl filterUpwardsInProof_10).symm
    have hd : dist z'.1 z.1 < ε := (mem_ball.mp filterUpwardsInProof_10).trans_le (min_le_left _ _)
    have hsub : ball z'.1 (ε - dist z'.1 z.1) ⊆ ball z.1 ε := ball_subset_ball' (by linarith)
    exact ⟨ε - dist z'.1 z.1, by linarith, hsub.trans hB, g, hc.mono hsub, hQuot_4.symm,
      fun T hT => hr' T (hsub hT), fun T hT => hR T (hsub hT), fun T hT => hL T (hsub hT)⟩
  have : Nonempty Q := ⟨Quot.mk _ ⟨0, hk⟩⟩
  let c : ℂ × ℂ → Q := fun z => Classical.epsilon (BallContinuousOnCondition S u a b h h' r β z)
  have hQuot_6 : ∀ z ∈ E, BallContinuousOnCondition S u a b h h' r β z (c z) := fun z hz =>
    Classical.epsilon_spec (hE1 z hz)
  have evalIdentity_74 : ∀ z ∈ E, ∀ q, BallContinuousOnCondition S u a b h h' r β z q → c z = q := fun z hz q hq =>
    hE2Impl z hz _ _ (hQuot_6 z hz) hq
  have hloc : ∀ z ∈ E, ∀ᶠ z' in 𝓝[E] z, c z' = c z := by
    intro z hz
    filter_upwards [nhdsWithin_le_nhds (hMap_3 z hz _ (hQuot_6 z hz)), self_mem_nhdsWithin]
      with w hw hwE
    exact evalIdentity_74 w hwE _ (hw hwE)
  set p : ℂ := ⟨β.re + r / 2, β.im⟩ with hp
  have hpB : p ∈ ball β r := hsq _ _ _ _ hr (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
  have hpre : β.re < p.re := by show β.re < β.re + r / 2; linarith
  let base : Fin k → ℂ × ℂ := fun j => (p, S.Y j (u, p.re, p.im))
  have hbase : ∀ j, base j ∈ E := fun j => hmemE p hpB hpre.ne' j
  have hBaseEqQuot : ∀ j, c (base j) = Quot.mk _ j := fun j => evalIdentity_74 _ (hbase j) _ (hBall_10 p hpB hpre j)
  have hstepImpl : ∀ i j, (S.M u a b h' * (S.M u a b h)⁻¹) i = j →
      base j ∈ connectedComponentIn E (base i) := fun i j hij =>
    OrderPresentedGroupTheory_2.connectedComponentInMembership_5 hC S u hk hreImpl himImpl hreg prodMulDistribHprod hpre hpB ⟨1, by simpa using hij⟩
  have htrans : ∀ {x y w : ℂ × ℂ}, y ∈ connectedComponentIn E x → w ∈ connectedComponentIn E y →
      w ∈ connectedComponentIn E x := fun h1 h2 => by rwa [connectedComponentIn_eq h1]
  have hBall_8 : ∀ T ∈ ball β r, β.re < T.re → ∀ j,
      base j ∈ connectedComponentIn E (T, S.Y j (u, T.re, T.im)) := by
    intro T hT hlt j
    have hHc : IsPreconnected (ball β r ∩ {T : ℂ | β.re < T.re}) :=
      ((convex_ball _ _).inter (convex_halfSpace_re_gt β.re)).isPreconnected
    exact connectedComponentInMembership_2 hHc
      (hBall_13 _ (fun T hT => hT.1) (fun T hT => hT.2.ne') j)
      (fun T hT => hmemE T hT.1 hT.2.ne' j) ⟨hT, hlt⟩ ⟨hpB, hpre⟩
  have hBall_12 : ∀ T ∈ ball β r, T.re < β.re → ∀ i,
      base (S.M u a b h i) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
    intro T hT hlt i
    set lieInProof_7 : ℂ := ⟨β.re - r / 2, β.im - r / 2⟩ with hpL
    set powBoundInProof_76 : ℂ := ⟨β.re + r / 2, β.im - r / 2⟩ with hValueEqZero_17
    have hr2Impl : (r / 2) ^ 2 + (r / 2) ^ 2 < r ^ 2 := by nlinarith
    have hLieIdentity_3 : lieInProof_7 ∈ ball β r := tMemBall hr.le (by simp only [hpL]; ring_nf; ring_nf at hr2Impl; linarith)
    have hPowBoundIdentity_18 : powBoundInProof_76 ∈ ball β r := tMemBall hr.le (by simp only [hValueEqZero_17]; ring_nf; ring_nf at hr2Impl; linarith)
    have hLieEqSub : lieInProof_7.re < β.re := by show β.re - r / 2 < β.re; linarith
    have hPowBoundEqAdd : β.re < powBoundInProof_76.re := by show β.re < β.re + r / 2; linarith
    have h1 : (lieInProof_7, S.Y i (u, lieInProof_7.re, lieInProof_7.im)) ∈ connectedComponentIn E (T, S.Y i (u, T.re, T.im)) := by
      have hHc : IsPreconnected (ball β r ∩ {T : ℂ | T.re < β.re}) :=
        ((convex_ball _ _).inter (convex_halfSpace_re_lt β.re)).isPreconnected
      exact connectedComponentInMembership_2 hHc
        (hBall_13 _ (fun T hT => hT.1) (fun T hT => hT.2.ne) i)
        (fun T hT => hmemE T hT.1 hT.2.ne i) ⟨hT, hlt⟩ ⟨hLieIdentity_3, hLieEqSub⟩
    obtain ⟨hAdm, hM⟩ := iccHsEq_2 hC S u hk hreImpl himImpl hreg (x₁ := lieInProof_7.re) (x₂ := powBoundInProof_76.re)
      (t := β.im - r / 2) (prodMulDistribHprod lieInProof_7 hLieIdentity_3).1.1.le hLieEqSub hPowBoundEqAdd (prodMulDistribHprod powBoundInProof_76 hPowBoundIdentity_18).1.2.le
      (prodMulDistribHprod lieInProof_7 hLieIdentity_3).2.1.le (by linarith)
    obtain ⟨η, hPowerSeriesIdentity_3, hMulEqMulNonneg_4, hη₁, hη₂⟩ := S.cross u lieInProof_7.re powBoundInProof_76.re (β.im - r / 2) i hAdm
    set HsImpl := (fun x : ℝ => (⟨x, β.im - r / 2⟩ : ℂ)) '' Icc lieInProof_7.re powBoundInProof_76.re
    have hHs : ∀ T ∈ HsImpl, T ∈ ball β r \ {β} := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨tMemBall hr.le ?_, fun hOneStrictBound_6 => ?_⟩
      · have hx1 := hx.1; have hx2 := hx.2
        simp only [hpL, hValueEqZero_17] at hx1 hx2
        have : (x - β.re) ^ 2 ≤ (r / 2) ^ 2 := by nlinarith
        show (x - β.re) ^ 2 + (β.im - r / 2 - β.im) ^ 2 < r ^ 2
        nlinarith
      · have := congrArg Complex.im (mem_singleton_iff.mp hOneStrictBound_6)
        simp at this; linarith
    have h2 : (powBoundInProof_76, η powBoundInProof_76.re) ∈ connectedComponentIn E (lieInProof_7, η lieInProof_7.re) :=
      connectedComponentInMembership_2 (f := fun T => η T.re)
        (isPreconnected_Icc.image _ (hContinuousIdentity_17 _).continuousOn)
        (hPowerSeriesIdentity_3.comp Complex.continuous_re.continuousOn (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        (by rintro _ ⟨x, hx, rfl⟩; exact (hPolynomialMembership _).2 ⟨hHs _ ⟨x, hx, rfl⟩, hsep _ (hHs _ ⟨x, hx, rfl⟩), hMulEqMulNonneg_4 x hx⟩)
        ⟨lieInProof_7.re, left_mem_Icc.mpr (by linarith), rfl⟩ ⟨powBoundInProof_76.re, right_mem_Icc.mpr (by linarith), rfl⟩
    rw [hη₁, hη₂, hM] at h2
    exact htrans h1 (htrans h2 (hBall_8 powBoundInProof_76 hPowBoundIdentity_18 hPowBoundEqAdd _))
  have hcover : ∀ z ∈ E, ∃ j, base j ∈ connectedComponentIn E z := by
    intro z hz
    obtain ⟨q, ε, hε, hB, g, hgcImpl, hgzImpl, hgr, hR, hL⟩ := hE1 z hz
    have hBallContinuousOn : ∀ T ∈ ball z.1 ε, (T, g T) ∈ connectedComponentIn E z := by
      intro T hT
      have := connectedComponentInMembership_2 (convex_ball z.1 ε).isPreconnected hgcImpl
        (fun T hT => (hPolynomialMembership _).2 ⟨hB hT, hsep T (hB hT), hgr T hT⟩) (mem_ball_self hε) hT
      rwa [hgzImpl] at this
    by_cases hCardIdentity_37 : β.re ≤ z.1.re
    · set T : ℂ := ⟨z.1.re + ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε :=
        hsq _ _ _ _ hε (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith) rfl
      have hAddIdentity_302 : β.re < T.re := by show β.re < z.1.re + ε / 2; linarith
      obtain ⟨j, hj, -⟩ := hR T hT hAddIdentity_302
      have := hBallContinuousOn T hT
      rw [hj] at this
      exact ⟨j, htrans this (hBall_8 T (hB hT).1 hAddIdentity_302 j)⟩
    · rw [not_le] at hCardIdentity_37
      set T : ℂ := ⟨z.1.re - ε / 2, z.1.im⟩
      have hT : T ∈ ball z.1 ε := hsq _ _ _ _ hε
        (by rw [show z.1.re - ε / 2 - z.1.re = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
            linarith) rfl
      have hAddIdentity_302 : T.re < β.re := by show z.1.re - ε / 2 < β.re; linarith
      obtain ⟨i, hi, -⟩ := hL T hT hAddIdentity_302
      have := hBallContinuousOn T hT
      rw [hi] at this
      exact ⟨_, htrans this (hBall_12 T (hB hT).1 hAddIdentity_302 i)⟩
  exact ApplyEqOfIsPreconnectedConnectedTheory.cardIdentity_100 c hloc base hbase hBaseEqQuot hstepImpl hcover

private theorem ballPos {a b h h' : ℝ} {β : ℂ} (hreImpl : β.re ∈ Ioo a b)
    (himImpl : β.im ∈ Ioo h h') :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∀ T ∈ ball β r, T.re ∈ Ioo a b ∧ T.im ∈ Ioo h h' := by
  have h₀ : 0 < min (min (β.re - a) (b - β.re)) (min (β.im - h) (h' - β.im)) := by
    simp only [lt_min_iff, sub_pos]; exact ⟨⟨hreImpl.1, hreImpl.2⟩, himImpl.1, himImpl.2⟩
  filter_upwards [Ioo_mem_nhdsGT h₀] with r ⟨hr, hr₀⟩
  refine ⟨hr, fun T hT => ?_⟩
  have hd : dist T β < r := mem_ball.mp hT
  have h1 : |T.re - β.re| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have h2 : |T.im - β.im| ≤ dist T β := by
    rw [dist_eq_norm, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have hm := lt_min_iff.mp hr₀
  have hm1 := lt_min_iff.mp hm.1
  have hm2Impl := lt_min_iff.mp hm.2
  obtain ⟨h1a, h1b⟩ := abs_sub_lt_iff.mp (h1.trans_lt hd)
  obtain ⟨h2aImpl, h2b⟩ := abs_sub_lt_iff.mp (h2.trans_lt hd)
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem filterUpwardsBallPos : ArithmeticCondition_555 := by
  intro hP hC k d S u a b h h' β hk hreImpl himImpl hreg
  refine ⟨?_, ?_⟩
  · filter_upwards [ballPos hreImpl himImpl] with r ⟨hr, prodMulDistribHprod⟩
    exact cardIdentity_202 hP hC S u hk hreImpl himImpl hreg hr prodMulDistribHprod
  · filter_upwards [ballPos hreImpl himImpl] with r ⟨hr, prodMulDistribHprod⟩
    intro x t j j' hT hx hj
    split_ifs at hj with hlt
    · exact OrderPresentedGroupTheory_2.connectedComponentInMembership_3 hC S u hk hreImpl himImpl hreg prodMulDistribHprod hlt hT hj
    · exact OrderPresentedGroupTheory_2.connectedComponentInMembership_5 hC S u hk hreImpl himImpl hreg prodMulDistribHprod
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hx)) hT hj

end Arithmetic.MilnorWood.RootMonodromy
