import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace unfoldVAddScale_2

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem topIdentity_4 {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) {β : S.endInProof} {x : F} (h : x ∈ M.idealMvPowerSeries β) :
    x ∈ M.idealMvPowerSeries (S.topInProof β) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy => h1 y ?_, h3, by rw [S.hTopIdentity]; exact h2⟩
  unfold EtaleCoordinates.Over at hy ⊢
  rw [S.hTopIdentity] at hy
  exact hy.symm

theorem topMemRangeBound_2 {S : FintFieldAlgRedData L} {β : S.endInProof} (h : β ∈ S.rangeBound) : S.topInProof β ∈ S.rangeBound := by
  unfold FintFieldAlgRedData.rangeBound at h ⊢
  rw [Set.Finite.mem_toFinset] at h ⊢
  intro h'
  rw [S.hTopIdentity] at h'
  exact h h'.symm

theorem rangeBoundIdentity_10 {S : FintFieldAlgRedData L} (i : S.ι) (P : PlaceImpl L (S.K i)) :
    S.wittVectorRangeBound i P = if (⟨i, P⟩ : S.endInProof) ∈ S.rangeBound then 1 else 0 := by
  unfold FintFieldAlgRedData.wittVectorRangeBound
  apply EqnLocallyOpensToBaseData.wittVectorIdentity_3
  refine (Set.Finite.preimage (f := Sigma.mk i) (fun _ _ _ _ h => sigma_mk_injective h)
    S.rangeBound.finite_toSet).subset ?_
  intro P hP
  by_contra h
  apply hP
  show (if (⟨i, P⟩ : S.endInProof) ∈ S.rangeBound then (1 : ℤ) else 0) = 0
  rw [ite_eq_right_iff]
  exact fun h' => absurd h' h

theorem valueNonneg_277 {S : FintFieldAlgRedData L} (i : S.ι) (P : PlaceImpl L (S.K i)) : 0 ≤ S.wittVectorRangeBound i P := by
  rw [rangeBoundIdentity_10]
  split_ifs <;> norm_num

theorem degreeNonneg {K : Type} [Field K] [Algebra L K] {D : EqnLocallyOpensToBaseData L K} (hD : 0 ≤ D) :
    0 ≤ D.asIdealEqP := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using hD P

end unfoldVAddScale_2

theorem unfoldVAddScale_2 : CardConditionSchemeSettingCondition_2 := by
  intro k hR hG1Impl mDifferentiableAt hO L Ω F _ _ _ _ _ _ t ht X b S M hM G n a hG hn ha
  have cl := k.aevalEqAlgebraMap
  have fixInProof_3 := cl.unfoldVAdd
  have placeCondition_9 := cl.addValuationWithTop
  have submatrixEqMul := k.scaleInProof ht hM
  obtain ⟨-, hRb⟩ := hR L Ω F t ht X b S M hM
  have g1 := hG1Impl L Ω F t ht X b S M hM G hG
  have gEqInl := hO L Ω F t ht X b S M hM
  have reg : ∀ β, ∀ x ∈ M.idealMvPowerSeries β, M.v β.1 x ≤ 1 ∧ β.2.oneLeFinrank 0 (M.red β.1 x) := fun β x hx =>
    ((hRb β).1 x).1 ((hRb β).2.2.2 x hx).1
  have hsub : ∀ i x y, M.v i x ≤ 1 → M.v i y ≤ 1 → M.v i (x - y) ≤ 1 := fun i x y hx hy =>
    ((M.v i).map_sub x y).trans (max_le hx hy)
  have hc : ∀ i, ∃ c : Ω, ∀ P, M.v i (c • G ⟨i, P⟩) = 1 := by
    intro i
    have := cl.ratFunc_8 L (S.K i)
    obtain ⟨P0⟩ : Nonempty (PlaceImpl L (S.K i)) := inferInstance
    obtain ⟨c, hc⟩ := submatrixEqMul.scale i (G ⟨i, P0⟩) (hG.ne _)
    refine ⟨c, fun P => ?_⟩
    rw [submatrixEqMul.smul] at hc ⊢
    rwa [hG.size i P P0]
  choose c hc using hc
  have hSumIdentity_3 : ∀ β : S.endInProof, M.v β.1 (c β.1 • G β) = 1 := fun β => hc β.1 β.2
  have hc0 : ∀ β : S.endInProof, algebraMap Ω F (c β.1) ≠ 0 := fun β h0 => by
    have := hSumIdentity_3 β
    rw [Algebra.smul_def, h0, zero_mul, map_zero] at this
    exact zero_ne_one this
  have hW : ∀ β : S.endInProof, M.red β.1 (c β.1 • G β) ≠ 0 := fun β h0 => by
    have := ((hM.polynomialIdentityEqZero β.1 _ (hSumIdentity_3 β).le).mp h0)
    rw [hSumIdentity_3 β] at this
    exact lt_irrefl _ this
  have hValuationPolynomial : ∀ β : S.endInProof, wittVectorIdeal M G β.1 β.2 = -β.2.valuationIdentity (M.red β.1 (c β.1 • G β)) := fun β => by
    rw [(g1.2.1 β).1, submatrixEqMul.qEqIdeal β (G β) (c β.1) (hSumIdentity_3 β)]
  have coeffReverse : ∀ β : S.endInProof, β.2.oneLeFinrank (-β.2.valuationIdentity (M.red β.1 (c β.1 • G β)))
      (M.red β.1 (c β.1 • G β))⁻¹ := fun β =>
    (β.2.valuationIdentityIff (inv_ne_zero (hW β))).mpr (by rw [β.2.orderIdentity fixInProof_3 (hW β)])
  have hca : ∀ β : S.endInProof, c β.1 • a β = (a β / G β) * (c β.1 • G β) := fun β => by
    rw [Algebra.smul_def, Algebra.smul_def]
    field_simp [hG.ne β]
  have algebraMapInProof_153 : ∀ β : S.endInProof, M.v β.1 (c β.1 • a β) ≤ 1 := fun β => by
    rw [hca, map_mul, hSumIdentity_3, mul_one]
    exact (reg β _ (ha β).1).1
  have hA : ∀ β : S.endInProof, β.2.oneLeFinrank (β.2.valuationIdentity (M.red β.1 (c β.1 • G β))) (M.red β.1 (c β.1 • a β)) :=
    fun β => by
      rw [hca, hM.polynomialIdentityIdentity _ _ _ (reg β _ (ha β).1).1 (hSumIdentity_3 β).le]
      simpa using β.2.algebraMapInProof_3 fixInProof_3 (reg β _ (ha β).1).2 ((β.2.valuationIdentityIff (hW β)).mpr le_rfl)
  have hf : ∀ i, ∃ f : S.K i, ∀ P : PlaceImpl L (S.K i),
      P.oneLeFinrank (n i P + S.wittVectorRangeBound i P - wittVectorIdeal M G i P) (f - M.red i (c i • a ⟨i, P⟩)) := by
    intro i
    set E : EqnLocallyOpensToBaseData L (S.K i) := wittVectorIdeal M G i - n i - S.wittVectorRangeBound i with hE
    have hbot : pImpl L ((1 : ℤ) • (S.X i).K + -E) = ⊥ := by
      apply cl.arithmeticCondition_5
      rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, EqnLocallyOpensToBaseData.mapNegEq, hE, EqnLocallyOpensToBaseData.aevalLeTotalDegree,
        EqnLocallyOpensToBaseData.aevalLeTotalDegree]
      have h1 : S.d i + (n i).asIdealEqP < (wittVectorIdeal M G i).asIdealEqP := (hn i).2
      have h2 : S.d i = ((S.X i).K + S.wittVectorRangeBound i).asIdealEqP := rfl
      rw [EqnLocallyOpensToBaseData.mLeAdd] at h2
      omega
    obtain ⟨f, hf1, hf2⟩ := (cl.dualInProof_7 L (S.K i) (S.X i) E ((n i).support ∪ (S.wittVectorRangeBound i).support)
      fun P => M.red i (c i • a ⟨i, P⟩)).mpr (by
        intro q hq
        have hq0Impl : q = 0 := by
          have h' : q ∈ pImpl L ((1 : ℤ) • (S.X i).K + -E) := hq
          rw [hbot] at h'
          exact (Submodule.mem_bot L).mp h'
        subst hq0Impl
        apply Finset.sum_eq_zero
        intro P _
        have h3 := (cl.ratFunc_13 L (S.K i) (S.X i) P 0 0 0).1
        simp only [mul_zero, add_zero] at h3 ⊢
        linear_combination -h3)
    refine ⟨f, fun P => ?_⟩
    have numInProof_6 : -(E P) = n i P + S.wittVectorRangeBound i P - wittVectorIdeal M G i P := by
      rw [hE]
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      ring
    by_cases hP : P ∈ (n i).support ∪ (S.wittVectorRangeBound i).support
    · rw [← numInProof_6]
      exact hf1 P hP
    · have hn0Impl : n i P = 0 := by
        by_contra h0
        exact hP (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h0))
      have hCoeffEqPosOfNeZero : S.wittVectorRangeBound i P = 0 := by
        by_contra h0
        exact hP (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h0))
      rw [← numInProof_6]
      apply P.subEqAddNeg fixInProof_3 placeCondition_9 (hf2 P hP)
      rw [numInProof_6, hn0Impl, hCoeffEqPosOfNeZero, zero_add, zero_sub, hValuationPolynomial ⟨i, P⟩, neg_neg]
      exact hA ⟨i, P⟩
  choose f hf using hf
  have hlift : ∀ i, ∃ y : F, M.v i y ≤ 1 ∧ M.red i y = f i := fun i => hM.hRedEqY i (f i)
  choose y hyv hyr using hlift
  set h : S.ι → F := fun i => (c i)⁻¹ • y i with hh
  have hdivImpl : ∀ β : S.endInProof, ∀ x, M.v β.1 x ≤ 1 → M.v β.1 (x / (c β.1 • G β)) ≤ 1 ∧
      M.red β.1 (x / (c β.1 • G β)) = M.red β.1 x * (M.red β.1 (c β.1 • G β))⁻¹ := by
    intro β x hx
    have hi : M.v β.1 (c β.1 • G β)⁻¹ = 1 := by rw [map_inv₀, hSumIdentity_3, inv_one]
    refine ⟨by rw [map_div₀, hSumIdentity_3, div_one]; exact hx, ?_⟩
    rw [div_eq_mul_inv, hM.polynomialIdentityIdentity _ _ _ hx hi.le, submatrixEqMul.inv _ _ (hSumIdentity_3 β)]
  have hFInProof_3 : ∀ β : S.endInProof, h β.1 / G β = y β.1 / (c β.1 • G β) := fun β => by
    simp only [hh, Algebra.smul_def, map_inv₀]
    have := hc0 β
    field_simp [hG.ne β]
  have hSubIdentity_33 : ∀ β : S.endInProof, (h β.1 - a β) / G β = (y β.1 - c β.1 • a β) / (c β.1 • G β) :=
    fun β => by
      simp only [hh, Algebra.smul_def, map_inv₀]
      have := hc0 β
      field_simp [hG.ne β]
  have hDegIdentity_2 : ∀ β : S.endInProof, M.v β.1 (h β.1 / G β) ≤ 1 := fun β => by
    rw [hFInProof_3]
    exact (hdivImpl β _ (hyv β.1)).1
  have hSubIdentity_38 : ∀ β : S.endInProof, M.v β.1 ((h β.1 - a β) / G β) ≤ 1 := fun β => by
    rw [sub_div]
    exact hsub _ _ _ (hDegIdentity_2 β) (reg β _ (ha β).1).1
  have key : ∀ β : S.endInProof, β.2.oneLeFinrank (n β.1 β.2 + S.wittVectorRangeBound β.1 β.2)
      (M.red β.1 ((h β.1 - a β) / G β)) := fun β => by
    have hvImpl := hsub _ _ _ (hyv β.1) (algebraMapInProof_153 β)
    rw [hSubIdentity_33, (hdivImpl β _ hvImpl).2, submatrixEqMul.sub _ _ _ (hyv β.1) (algebraMapInProof_153 β), hyr]
    refine β.2.leTransInProof (le_of_eq ?_) (β.2.algebraMapInProof_3 fixInProof_3 (hf β.1 β.2) (coeffReverse β))
    rw [hValuationPolynomial β]
    ring
  have evalIdentity_26 : ∀ (γ : S.endInProof) (x z : F), M.v γ.1 x ≤ 1 → M.v γ.1 z ≤ 1 → γ.2.oneLeFinrank 0 (M.red γ.1 z) →
      γ.2.oneLeFinrank 1 (M.red γ.1 (x - z)) → γ.2.oneLeFinrank 0 (M.red γ.1 x) ∧ M.ev γ x = M.ev γ z := by
    intro γ x z hx hz hz0Impl h1
    have hr : M.red γ.1 x = M.red γ.1 (x - z) + M.red γ.1 z := by
      rw [← hM.polynomialIdentityIdentity_2 _ _ _ (hsub _ _ _ hx hz) hz, sub_add_cancel]
    refine ⟨by rw [hr]; exact placeCondition_9 _ _ γ.2 0 _ _ (γ.2.leTransInProof (by norm_num) h1) hz0Impl, ?_⟩
    show γ.2.val (M.red γ.1 x) = γ.2.val (M.red γ.1 z)
    apply γ.2.aevalEqC fixInProof_3 placeCondition_9 cl.ratFunc cl.ratFunc_2
    rw [hr, add_sub_assoc]
    exact placeCondition_9 _ _ γ.2 1 _ _ h1 (γ.2.algebraMapInProof_8 cl.ratFunc_2 hz0Impl)
  have valueEqZero_174 : ∀ (γ : S.endInProof) (x z : F), M.v γ.1 x ≤ 1 → M.v γ.1 z ≤ 1 →
      γ.2.oneLeFinrank 0 (M.red γ.1 z) → γ.2.oneLeFinrank 0 (M.red γ.1 (x - z)) → γ.2.oneLeFinrank 0 (M.red γ.1 x) := by
    intro γ x z hx hz hz0Impl h0
    rw [← sub_add_cancel x z, hM.polynomialIdentityIdentity_2 _ _ _ (hsub _ _ _ hx hz) hz]
    exact placeCondition_9 _ _ γ.2 0 _ _ h0 hz0Impl
  have hbrImpl : ∀ β : S.endInProof, h β.1 / G β ∈ valuationSubringInProof_17 M β := fun β => by
    rw [(hRb β).1]
    have hz := reg β _ (ha β).1
    refine ⟨hDegIdentity_2 β, valueEqZero_174 β _ _ (hDegIdentity_2 β) hz.1 hz.2 ?_⟩
    rw [← sub_div]
    refine β.2.leTransInProof ?_ (key β)
    have := (hn β.1).1 β.2
    have := unfoldVAddScale_2.valueNonneg_277 β.1 β.2
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  have hnn : ∀ γ : S.endInProof, γ ∈ S.rangeBound → 1 ≤ n γ.1 γ.2 + S.wittVectorRangeBound γ.1 γ.2 := fun γ hγ => by
    have hc1 : S.wittVectorRangeBound γ.1 γ.2 = 1 := by
      rw [unfoldVAddScale_2.rangeBoundIdentity_10]
      split_ifs with h'
      · rfl
      · exact absurd hγ h'
    have := (hn γ.1).1 γ.2
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  have elimNode : ∀ β ∈ S.rangeBound, M.ev β (h β.1 / G β) = M.ev (S.topInProof β) (h (S.topInProof β).1 / G β) := by
    intro β hβ
    have hz := reg β _ (ha β).1
    have e1 := (evalIdentity_26 β _ _ (hDegIdentity_2 β) hz.1 hz.2 (by
      rw [← sub_div]; exact β.2.leTransInProof (hnn β hβ) (key β))).2
    have hγ : S.topInProof β ∈ S.rangeBound := unfoldVAddScale_2.topMemRangeBound_2 hβ
    have hRegIdentity := reg (S.topInProof β) _ (unfoldVAddScale_2.topIdentity_4 M (ha β).1)
    have hRegIdentity_2 := reg (S.topInProof β) _ (unfoldVAddScale_2.topIdentity_4 M (hG.topInProof β))
    have hDistTriangleIdentity : a (S.topInProof β) = a β := (ha β).2
    have hWithTopIdentity_4 : h (S.topInProof β).1 / G β = (h (S.topInProof β).1 / G (S.topInProof β)) * (G (S.topInProof β) / G β) := by
      field_simp [hG.ne β, hG.ne (S.topInProof β)]
    have hWithTopIdentity_3 : h (S.topInProof β).1 / G β - a β / G β =
        ((h (S.topInProof β).1 - a (S.topInProof β)) / G (S.topInProof β)) * (G (S.topInProof β) / G β) := by
      rw [hDistTriangleIdentity]
      field_simp [hG.ne β, hG.ne (S.topInProof β)]
    have hx' : M.v (S.topInProof β).1 (h (S.topInProof β).1 / G β) ≤ 1 := by
      rw [hWithTopIdentity_4, map_mul]
      exact mul_le_one' (hDegIdentity_2 _) hRegIdentity_2.1
    have e2 := (evalIdentity_26 (S.topInProof β) _ _ hx' hRegIdentity.1 hRegIdentity.2 (by
      rw [hWithTopIdentity_3, hM.polynomialIdentityIdentity _ _ _ (hSubIdentity_38 _) hRegIdentity_2.1]
      refine (S.topInProof β).2.leTransInProof ?_ ((S.topInProof β).2.algebraMapInProof_3 fixInProof_3 (key _) hRegIdentity_2.2)
      have := hnn _ hγ
      omega)).2
    have e3Impl := ((hRb β).2.2.2 _ (ha β).1).2.1
    rw [e1, e2, e3Impl]
  have cardCondition_62 : toAffinePoint_2 M G (∅ : Set S.ι) := by
    refine ⟨fun β _ h0 => by simp at h0, fun i h0 => by simp at h0, fun i _ => ?_⟩
    have := unfoldVAddScale_2.degreeNonneg (hn i).1
    have h1 := (hn i).2
    omega
  obtain ⟨-, hon⟩ := gEqInl G ∅ hG cardCondition_62
  obtain ⟨φ, hφ, incInProof⟩ := hon h hbrImpl elimNode
  refine ⟨φ, hφ, fun β => ?_⟩
  have heightLeFinrank : arithmeticInProof_21 M G β.1 = M.v β.1 (G β) := (g1.2.1 β).2.2.1
  have hG0Impl : 0 < M.v β.1 (G β) := by
    rw [pos_iff_ne_zero]
    exact (M.v β.1).ne_zero_iff.mpr (hG.ne β)
  have hlt : M.v β.1 ((φ - h β.1) / G β) < 1 := by
    rw [map_div₀, div_lt_one hG0Impl, ← heightLeFinrank]
    exact incInProof β.1
  have hsplit : (φ - a β) / G β = (φ - h β.1) / G β + (h β.1 - a β) / G β := by ring
  rw [hsplit, hM.polynomialIdentityIdentity_2 _ _ _ hlt.le (hSubIdentity_38 β), (hM.polynomialIdentityEqZero _ _ hlt.le).mpr hlt, zero_add]
  exact key β

end Arithmetic.Parshin.NodalReduction
