import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

namespace GenConditionCondition_4

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem cMemAsIdeal (hC : CardInjectiveSupportMonomialPrimes) (E : EqnLocallyOpensToBaseData k F) (P : PlaceImpl k F)
    (h : 2 * (genusImpl k F : ℤ) ≤ E.asIdealEqP) : ∃ f ∈ pImpl k E, f ≠ 0 ∧ P.valuationIdentity f = -E P := by
  have hn := hC.ratFunc_14 k F E P h
  have := hC.ratFunc_5 k F (E - Finsupp.single P 1)
  have hnot : ¬ pImpl k E ≤ pImpl k (E - Finsupp.single P 1) := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hf, hf'⟩ := Set.not_subset.mp hnot
  have rEqZero : f ≠ 0 := fun h0 => hf' (h0 ▸ Submodule.zero_mem _)
  have hI := hC.placeCondition
  have hE := (hI k F E f).mp hf
  have hEImpl : ¬ ∀ Q : PlaceImpl k F, Q.oneLeFinrank (-((E - Finsupp.single P 1 : EqnLocallyOpensToBaseData k F) Q)) f :=
    fun h' => hf' ((hI k F _ f).mpr h')
  push Not at hEImpl
  obtain ⟨Q, hQ⟩ := hEImpl
  have hQP : Q = P := by
    by_contra hNeInProof
    apply hQ
    have hs : (E - Finsupp.single P 1 : EqnLocallyOpensToBaseData k F) Q = E Q := by
      have hPQ : P ≠ Q := fun h => hNeInProof h.symm
      simp [hPQ]
    rw [hs]
    exact hE Q
  subst hQP
  refine ⟨f, hf, rEqZero, ?_⟩
  have h1 := (Q.valuationIdentityIff rEqZero).mp (hE Q)
  have h2 : ¬ (-((E - Finsupp.single Q 1 : EqnLocallyOpensToBaseData k F) Q) ≤ Q.valuationIdentity f) := fun h' => hQ (Or.inr h')
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
  omega

theorem valueEqZero_1330 (hC : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl k F) {a : F} (h : Q.oneLeFinrank 1 a) : Q.val a = 0 :=
  Q.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (by simpa using h)

theorem valuationNeZero (hC : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl k F) {a : F} (ha : a ≠ 0) (h : Q.valuationIdentity a = 0) :
    Q.val a ≠ 0 := by
  intro hvImpl
  have h1 := Q.algebraMapInProof_8 hC.ratFunc_2 ((Q.valuationIdentityIff ha).mpr h.ge)
  rw [hvImpl, map_zero, sub_zero, Q.valuationIdentityIff ha] at h1
  omega

omit [IrreducibleSubmoduleCondition k F] in
theorem finsuppEqMul (P : PlaceImpl k F) (a : ℤ) : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P a : EqnLocallyOpensToBaseData k F) = a := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  simp [Finsupp.sum_single_index]

end GenConditionCondition_4

open GenConditionCondition_4 in
theorem locSkel_2 : GenConditionCondition_4 := by
  intro T L _ S γ n hd
  have hC := T.evalEqPow.aevalEqAlgebraMap
  obtain ⟨-, hLocSkel_2, hgen, -, -, hsecImpl, -⟩ := T.loc.skel L S
  obtain ⟨i, P⟩ := γ
  set G : EqnLocallyOpensToBaseData L (S.K i) := n • (S.X i).K + n • S.wittVectorRangeBound i with hG
  have hGLeLam : ∀ Q, G Q = n * (S.X i).K Q + n * S.wittVectorRangeBound i Q := fun Q => by simp [hG]
  have hc : ∀ Q, S.wittVectorRangeBound i Q = if (⟨i, Q⟩ : S.endInProof) ∈ S.rangeBound then 1 else 0 := hLocSkel_2 i
  have hFDistinct : ∀ (Q : PlaceImpl L (S.K i)) (f : S.K i), f ≠ 0 →
      Q.valuationIdentity (f * S.gen ⟨i, Q⟩ ^ n) = Q.valuationIdentity f + G Q := by
    intro Q f hf
    have hg := hgen ⟨i, Q⟩
    rw [hC.unfoldVAdd _ _ Q f _ hf (zpow_ne_zero n hg.1), Q.valuationIdentityIdentity hC.unfoldVAdd hg.1, hg.2, hGLeLam]
    ring
  have hBuild : ∀ (E : EqnLocallyOpensToBaseData L (S.K i)) (f : S.K i), f ∈ pImpl L E → f ≠ 0 → ∀ Q,
      -E Q ≤ Q.valuationIdentity f := fun E f hf rEqZero Q => (Q.valuationIdentityIff rEqZero).mp ((hC.placeCondition _ _ E f).mp hf Q)
  have build : ∀ f : S.K i, f ∈ pImpl L (n • (S.X i).K + (n • S.wittVectorRangeBound i + 0)) →
      (∀ Q : PlaceImpl L (S.K i), (⟨i, Q⟩ : S.endInProof) ∈ S.rangeBound → Q.oneLeFinrank 1 (f * S.gen ⟨i, Q⟩ ^ n)) →
      (Pi.single i f : ∀ j, S.K j) ∈ S.mvPowerSeries_2 n 0 := by
    intro f hf hvImpl
    have evalIff_4 : ∀ β ∈ S.rangeBound,
        β.2.val ((Pi.single i f : ∀ j, S.K j) β.1 * S.gen β ^ n) = 0 := by
      rintro ⟨j, Q⟩ hβ
      by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact valueEqZero_1330 hC Q (hvImpl Q hβ)
      · simp only [Pi.single_eq_of_ne hj, zero_mul]
        exact valueEqZero_1330 hC Q (Or.inl rfl)
    rw [hsecImpl n 0 _ (fun _ _ => rfl)]
    refine ⟨fun j => ?_, fun β hβ => ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact hf
      · rw [Pi.single_eq_of_ne hj]
        exact Submodule.zero_mem _
    · rw [evalIff_4 β hβ, evalIff_4 (S.topInProof β) (S.topMemRangeBound.mpr hβ), mul_zero]
  have hK := hC.ratFunc_7 L (S.K i) (S.X i)
  have hdi : S.d i = (S.X i).K.asIdealEqP + (S.wittVectorRangeBound i).asIdealEqP := EqnLocallyOpensToBaseData.mLeAdd _ _
  have differentiableAtInProof_33 : G.asIdealEqP = n * (S.X i).K.asIdealEqP + n * (S.wittVectorRangeBound i).asIdealEqP := by
    rw [hG, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, EqnLocallyOpensToBaseData.minpolyLeNatDegree]
  have hd' : 0 < S.d i := hd
  have hLtInProof_14 : ∀ Q, 0 ≤ S.wittVectorRangeBound i Q ∧ S.wittVectorRangeBound i Q ≤ 1 := fun Q => by rw [hc Q]; split_ifs <;> simp
  refine ⟨fun h3 hP => ?_, fun h7 => ?_⟩
  ·
    obtain ⟨f, hfE, rEqZero, hfP⟩ := cMemAsIdeal hC (G - S.wittVectorRangeBound i) P (by
      rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, differentiableAtInProof_33]
      nlinarith)
    have hcP : S.wittVectorRangeBound i P = 0 := by simp [hc P, hP]
    have hlowImpl := hBuild _ f hfE rEqZero
    refine ⟨Pi.single i f, build f ?_ ?_, ?_⟩
    · rw [hC.placeCondition]
      intro Q
      rw [Q.valuationIdentityIff rEqZero]
      have h1 : -(G Q - S.wittVectorRangeBound i Q) ≤ Q.valuationIdentity f := by simpa using hlowImpl Q
      have h2 := (hLtInProof_14 Q).1
      have h4 : (n • (S.X i).K + (n • S.wittVectorRangeBound i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      linarith
    · intro Q hQ
      rw [Q.valuationIdentityIff (mul_ne_zero rEqZero (zpow_ne_zero n (hgen ⟨i, Q⟩).1)), hFDistinct Q f rEqZero]
      have h1 := hlowImpl Q
      have h2 : S.wittVectorRangeBound i Q = 1 := by simp [hc Q, hQ]
      simp only [Finsupp.coe_sub, Pi.sub_apply] at h1
      linarith
    · show P.val ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) ≠ 0
      rw [Pi.single_eq_same]
      apply valuationNeZero hC P (mul_ne_zero rEqZero (zpow_ne_zero n (hgen ⟨i, P⟩).1))
      rw [hFDistinct P f rEqZero, hfP]
      simp [hcP]
  ·
    set E : EqnLocallyOpensToBaseData L (S.K i) := G - (2 : ℤ) • S.wittVectorRangeBound i + Finsupp.single P (2 * S.wittVectorRangeBound i P - 1)
      with hE
    have hGt_9 : ∀ Q, E Q = G Q - 2 * S.wittVectorRangeBound i Q + if P = Q then 2 * S.wittVectorRangeBound i P - 1 else 0 :=
      fun Q => by by_cases h : P = Q <;> simp [hE, h]
    obtain ⟨f, hfE, rEqZero, hfP⟩ := cMemAsIdeal hC E P (by
      rw [hE, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.minpolyLeNatDegree, finsuppEqMul, differentiableAtInProof_33]
      have := (hLtInProof_14 P).1
      have hMulLeMulOfNonnegLeftIdentity : 7 * S.d i ≤ n * S.d i := by nlinarith
      nlinarith)
    have hlowImpl := hBuild _ f hfE rEqZero
    have hordImpl : ∀ Q, Q.valuationIdentity (f * S.gen ⟨i, Q⟩ ^ n) = Q.valuationIdentity f + G Q := fun Q => hFDistinct Q f rEqZero
    have hXDistinct : P.valuationIdentity (f * S.gen ⟨i, P⟩ ^ n) = 1 := by
      rw [hordImpl, hfP, hGt_9]
      simp only [↓reduceIte]
      ring
    have hIsOpenEqErase : ∀ Q, (⟨i, Q⟩ : S.endInProof) ∈ S.rangeBound → Q ≠ P → 2 ≤ Q.valuationIdentity (f * S.gen ⟨i, Q⟩ ^ n) := by
      intro Q hQ hNeInProof
      have h1 := hlowImpl Q
      have hPQ : P ≠ Q := fun h => hNeInProof h.symm
      rw [hGt_9] at h1
      simp only [hPQ, ↓reduceIte, add_zero] at h1
      have h2 : S.wittVectorRangeBound i Q = 1 := by simp [hc Q, hQ]
      rw [hordImpl]
      linarith
    have hg0 : ∀ Q, f * S.gen ⟨i, Q⟩ ^ n ≠ 0 := fun Q => mul_ne_zero rEqZero (zpow_ne_zero n (hgen ⟨i, Q⟩).1)
    refine ⟨Pi.single i f, build f ?_ ?_, ?_, ?_⟩
    · rw [hC.placeCondition]
      intro Q
      rw [Q.valuationIdentityIff rEqZero]
      have h1 := hlowImpl Q
      have h2 := hLtInProof_14 Q
      have h3 := hLtInProof_14 P
      rw [hGt_9] at h1
      have h4 : (n • (S.X i).K + (n • S.wittVectorRangeBound i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      split_ifs at h1 with hPQ
      · subst hPQ
        linarith
      · linarith
    · intro Q hQ
      rw [Q.valuationIdentityIff (hg0 Q)]
      by_cases hQP : Q = P
      · subst hQP
        rw [hXDistinct]
      · linarith [hIsOpenEqErase Q hQ hQP]
    · show P.valuationIdentity ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) = 1
      rw [Pi.single_eq_same]
      exact hXDistinct
    · rintro ⟨j, Q⟩ hβ hNeInProof
      by_cases hj : j = i
      · subst hj
        have hQP : Q ≠ P := fun h => hNeInProof (by rw [h])
        show Q.oneLeFinrank 2 ((Pi.single j f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_same, Q.valuationIdentityIff (hg0 Q)]
        exact hIsOpenEqErase Q hβ hQP
      · show Q.oneLeFinrank 2 ((Pi.single i f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_of_ne hj, zero_mul]
        exact Or.inl rfl

end Arithmetic.Parshin.Loc
