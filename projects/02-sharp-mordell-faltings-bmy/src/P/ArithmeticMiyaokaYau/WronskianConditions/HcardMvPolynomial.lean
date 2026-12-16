import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem hcardMvPolynomial : LiftCondition_51 := by
  intro T hb hI hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E μ k s t hE hP
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have fromBlocksIdentity := (hb L Ω F t₀ hB X b S M hM k).1
  have id := hI L Ω F t₀ hB X b S M hM
  have coeffIffRange := (T.rings L Ω F t₀ hB X b S M hM).2
  have sk := T.loc.skel L S
  have hS := hE.primInProof
  have en : ∀ {β}, β ∈ S.topIdentity ↔ β ∈ S.rangeBound ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.topIdentity, S.val (S.topInProof β).1 = 2 ∧ S.signIdentity β ∈ S.topIdentity := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have hSmallIdentity_4 := fun γ => M.algebraMapMembership_3 hC hM.toValuationAlgebraMapInjRedData γ hE.small.2.le
  have mapMulMulNeZeroEq := fun β (h : β ∈ E) => hT L Ω F t₀ hB X b S M hM hS β (hE.mulMemOfReal.1 h)
    ((hE.len β h).1.trans_lt (hE.len β h).2) k
  have sh := fun β (h : β ∈ E) => hP.short _ (fa β (hE.mulMemOfReal.1 h)).2 ((hE.mulMemOfReal.2 β (hE.mulMemOfReal.1 h)).mp h)
  have existsSubalgebraIsAlgebraic := fun β h => mapMulMulNeZeroEq β h s hP.mem.1 (hP.node β (en.1 (hE.mulMemOfReal.1 h)).1).1 (sh β h).1 μ (hE.len β h).1
  have tt := fun β h => mapMulMulNeZeroEq β h t hP.mem.2.1 (hP.node β (en.1 (hE.mulMemOfReal.1 h)).1).2 (sh β h).2 μ (hE.len β h).1
  have fl : ∀ γ ∈ S.rangeBound, ∀ a, SmoothMatrixMembershipCondition X M (S.topInProof γ) k s t a → SmoothMatrixMembershipCondition X M γ k s t a := by
    rintro γ hγ _ ⟨u, hu, v, hvImpl, rfl⟩
    rw [M.topIdentity_4] at hu hvImpl
    have m1 : (-1) ^ k ∈ M.ring hC γ := pow_mem (neg_mem (one_mem _)) _
    refine ⟨_, mul_mem m1 hu, _, mul_mem m1 hvImpl, ?_⟩
    rw [(T.loc.parInProof L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow]
    ring
  have lo : ∀ β ∈ E, ∀ a, ParTopCondition M β a → SmoothMatrixMembershipCondition X M β k s t (μ • a) := by
    rintro β hβ _ ⟨a, ha, a', ha', rfl⟩
    have n1 := (en.1 (hE.mulMemOfReal.1 hβ)).1
    obtain ⟨a1, m1, g1, prodEqMul, -, e1⟩ := (existsSubalgebraIsAlgebraic β hβ).2
    obtain ⟨a0, maxLeMaxRightMap, g0Impl, modelInProof, u0, e0⟩ := (tt β hβ).2
    obtain ⟨l1, analyticAtInProof⟩ := hP.long β hβ
    obtain ⟨-, -, -, -, -, i1Impl, i2Impl, i3Impl⟩ := id β
    rw [idealIdentity_6, e1, i3Impl n1 _ m1 _ (i1Impl μ hE.small.2.le _ prodEqMul)] at l1
    rw [idealIdentity_6, e0, i3Impl n1 _ maxLeMaxRightMap _ (i1Impl μ hE.small.2.le _ modelInProof)] at analyticAtInProof
    have x1 := (hM.par β).2.1
    have x0 : M.red β.1 (M.par β) ≠ 0 := fun h => by simp [h, PlaceImpl.valuationEqWithZero] at x1
    have v1 : M.ev β a1 ≠ 0 := by
      have tendstoGtAtTop : M.red β.1 a1 ≠ 0 := fun h => by simp [h, PlaceImpl.valuationEqWithZero] at l1
      rw [hC.unfoldVAdd _ _ _ _ _ x0 tendstoGtAtTop, x1] at l1
      exact (PlaceImpl.valuationIdentityIff_2 _ hC tendstoGtAtTop (hm.value β _ m1).1).mpr (by omega)
    have v0 : M.ev β a0 = 0 := (PlaceImpl.iffAlgebraMap _ hC (hm.value β _ maxLeMaxRightMap).1).mpr <| by
      by_cases tendstoGtAtTop : M.red β.1 a0 = 0
      · exact .inl tendstoGtAtTop
      · rw [PlaceImpl.valuationIdentityIff _ (mul_ne_zero x0 tendstoGtAtTop), hC.unfoldVAdd _ _ _ _ _ x0 tendstoGtAtTop, x1] at analyticAtInProof
        exact .inr (by omega)
    replace m1 : a1 ∈ M.ring hC β := m1
    replace maxLeMaxRightMap : a0 ∈ M.ring hC β := maxLeMaxRightMap
    replace prodEqMul : g1 ∈ M.ring hC β := prodEqMul
    replace modelInProof : g0Impl ∈ M.ring hC β := modelInProof
    have q1Impl := mul_mem m1 modelInProof
    have q2Impl := mul_mem maxLeMaxRightMap (neg_mem prodEqMul)
    obtain ⟨d0, d1⟩ := ((coeffIffRange β).2.2.2 _ (add_mem q1Impl q2Impl)).2.2.2.mp (by
      rw [(i2Impl _ q1Impl _ q2Impl).1, (i2Impl _ m1 _ modelInProof).2, (i2Impl _ maxLeMaxRightMap _ (neg_mem prodEqMul)).2, v0, zero_mul, add_zero]
      exact mul_ne_zero v1 u0)
    refine ⟨_, mul_mem (sub_mem (mul_mem modelInProof (mul_mem (hSmallIdentity_4 β) ha)) (mul_mem maxLeMaxRightMap ha')) d1,
      _, mul_mem (sub_mem (mul_mem m1 ha') (mul_mem prodEqMul (mul_mem (hSmallIdentity_4 β) ha))) d1, ?_⟩
    rw [e1, e0, ← mul_assoc _ _ _⁻¹, ← mul_assoc _ _ _⁻¹, ← add_mul, eq_mul_inv_iff_mul_eq₀ d0]
    simp only [Algebra.smul_def]
    ring
  have colIdentity : ∀ γ : S.endInProof, S.d γ.1 = 0 → S.topInProof γ ∉ E → ∀ a ∈ M.idealMvPowerSeries γ, SmoothMatrixMembershipCondition X M γ k s t (μ • a) := fun γ h h' a ha => by
    have v2 := sk.1 γ.1
    rw [h, (hS.1 _).2 h] at v2
    obtain ⟨δ, hδ⟩ := Finset.card_pos.mp (show 0 < S.val γ.1 by omega)
    obtain ⟨naturalInProof_38, derivationInProof_10⟩ := Finset.mem_filter.mp hδ
    have oneMemPow : S.topInProof δ ∈ S.topIdentity := en.2 ⟨S.topMemRangeBound.mpr naturalInProof_38, (hS.2 δ naturalInProof_38).mp (derivationInProof_10 ▸ h)⟩
    obtain ⟨β, hβ, e⟩ : ∃ β ∈ E, γ.1 = (S.topInProof β).1 := by
      by_cases h2 : S.topInProof δ ∈ E
      · exact ⟨_, h2, by rw [S.hTopIdentity, derivationInProof_10]⟩
      · obtain ⟨f1, -, -, f4⟩ := fb _ oneMemPow
        exact ⟨_, not_not.mp (mt (hE.mulMemOfReal.2 _ oneMemPow).mpr h2), by
          rw [(f4 _ (S.topMemRangeBound.mpr f1)).mpr (.inr rfl), S.hTopIdentity, derivationInProof_10]⟩
    obtain ⟨u, hu, e'⟩ := (existsSubalgebraIsAlgebraic β hβ).1 γ e fun h2 => h' (by rwa [h2, S.hTopIdentity])
    exact ⟨_, (M.ring hC γ).mul_mem hu ha, 0, (M.ring hC γ).zero_mem, by rw [Algebra.smul_def, e']; ring⟩
  intro γ a ha hJImpl
  by_cases h1 : γ ∈ E
  · exact lo γ h1 a (hJImpl (.inl h1))
  by_cases h2 : S.topInProof γ ∈ E
  · exact fl γ (S.topMemRangeBound.mp (en.1 (hE.mulMemOfReal.1 h2)).1) _ (lo _ h2 a (((id γ).1 a).mpr (hJImpl (.inr h2))))
  rcases (hS.1 γ.1).1.eq_or_lt with h3 | h3
  · exact colIdentity γ h3.symm h2 a ha
  by_cases h4 : γ ∈ S.rangeBound
  · exact fl γ h4 _ (colIdentity _ ((hS.2 _ (S.topMemRangeBound.mpr h4)).mpr (by rwa [S.hTopIdentity])) (by rwa [S.hTopIdentity]) a
      (by rwa [M.topIdentity_4]))
  have m := (id γ).2.2.2.2.2.1 μ hE.small.2.le a ha
  rcases hP.smooth γ h4 h3 with h | h
  · obtain ⟨d0, d1⟩ := ((coeffIffRange γ).2.2.2 _ ((fromBlocksIdentity s).mp hP.mem.1 γ)).2.2.2.mp h
    exact ⟨_, (M.ring hC γ).mul_mem d1 m, 0, (M.ring hC γ).zero_mem, by rw [mul_inv_cancel_left₀ d0]; ring⟩
  · obtain ⟨d0, d1⟩ := ((coeffIffRange γ).2.2.2 _ ((fromBlocksIdentity t).mp hP.mem.2.1 γ)).2.2.2.mp h
    exact ⟨0, (M.ring hC γ).zero_mem, _, (M.ring hC γ).mul_mem d1 m, by rw [mul_inv_cancel_left₀ d0]; ring⟩

end Arithmetic.Parshin.Loc
