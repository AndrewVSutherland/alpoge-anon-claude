import P.CanonicalClassInequality.IntersectionPairing.InterHs

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem Sub.lift (C : Sub Ω x) (T : EvenAevalIdentityValuationData K) (h : ∀ a ∈ T.1, ∃ a', algebraMap C.F K a' = a) :
    ∃ s : T.1 → C.F, (∀ e, algebraMap C.F K (s e) = e) ∧ Finset.univ.image (algebraMap C.F K ∘ s) = T.1 ∧ s ≠ 0 ∧
      idealInclusion (algebraMap C.F K ∘ s) = Finsupp.single T 1 := by
  choose s hs using h
  obtain ⟨a, ha, h0⟩ := T.2
  have h1 : Finset.univ.image (algebraMap C.F K ∘ fun e : T.1 => s e.1 e.2) = T.1 := by
    ext a
    simp [hs]
  have h2 : (fun e : T.1 => s e.1 e.2) ≠ 0 := Function.ne_iff.2 ⟨⟨a, ha⟩, fun h => h0 (by
    rw [← hs a ha, h]; simp)⟩
  obtain ⟨T', e1, e2⟩ := univIdentity_7 (valueNeZero_120 (algebraMap C.F K) h2)
  exact ⟨_, fun e => hs e.1 e.2, h1, h2, by rw [e2, Subtype.ext (e1.trans h1)]⟩

theorem Sub.linearMapIdentity_11 {C C₁ C₂ : Sub Ω x} {j₁ : C₁.F →ₐ[Ω] C.F} {j₂ : C₂.F →ₐ[Ω] C.F}
    (h₁ : ∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) (h₂ : ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s₁ : ι → C₁.F} {s₂ : κ → C₂.F}
    (h : Finset.univ.image (algebraMap C₁.F K ∘ s₁) = Finset.univ.image (algebraMap C₂.F K ∘ s₂)) :
    Set.range (j₁ ∘ s₁) = Set.range (j₂ ∘ s₂) := by
  ext a
  have := Finset.ext_iff.1 h (algebraMap C.F K a)
  simpa [← h₁, ← h₂] using this

theorem ArithmeticInterCondition_2.up (hP : IdealBirationalCondition) (hG : CharZeroIntermediateFieldCondition) (hI : Indep) (hE : SpaceAnalyticAtCondition) (ht : ElimInrCondition L t) {C C' : Sub Ω x}
    (hy : Transcendental Ω C.y) {j : C.F →ₐ[Ω] C'.F} (hj : ∀ a, algebraMap C'.F K (j a) = algebraMap C.F K a)
    {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → C.F} {s' : κ → C.F} {Φ Φ' σ τ} (h1 : ElimCondition_2 Φ s) (h2 : ElimCondition_2 Φ s')
    (h3 : ElimCondition_2 Φ' (j ∘ s)) (h4 : ElimCondition_2 Φ' (j ∘ s')) (hσ : ValuationCondition L t Φ s σ) (hτ : ValuationCondition L t Φ' (j ∘ s) τ) :
    finrank Ω⟮C.y⟯ C.F * ackBound L t (j ∘ s') (j ∘ s) τ = finrank Ω⟮C'.y⟯ C'.F * ackBound L t s' s σ := by
  have := ht.infiniteInProof
  obtain ⟨Z, z1Impl, z2Impl⟩ := hG L Ω _ t ht ι s h1.1 Φ ∅ h1
  obtain ⟨Z', hTopIdentity_15, hInter_65⟩ := hG L Ω _ t ht ι _ h3.1 Φ' ∅ h3
  obtain ⟨l, hl⟩ := hP L ι (Z ∪ Z') (by simp [z1Impl, hTopIdentity_15])
  have a := (z2Impl l fun z hz => hl z (Finset.mem_union_left _ hz)).1
  have a' := (hInter_65 l fun z hz => hl z (Finset.mem_union_right _ hz)).1
  obtain ⟨d, -, d1, d2⟩ := hE L Ω _ t ht _ j C.y hy
  rw [show j C.y = C'.y from (algebraMap C'.F K).injective (by rw [hj, C.hy, C'.hy])] at d1
  rw [(hI L Ω _ t ht ι s h1.1 κ s' Φ Φ σ _ h1 h2 h1 h2 hσ).2 a,
    (hI L Ω _ t ht ι _ h3.1 κ _ Φ' Φ' τ _ h3 h4 h3 h4 hτ).2 a',
    show powMemSpan Ω (j ∘ s) l = j (powMemSpan Ω s l) by simp [powMemSpan], (d2 ι s h1.1).2 κ s' _ h2.1 a.1, d1]
  push_cast
  ring

theorem liftMemUnionLeft : FamIndepCondition_6 := by
  intro hF hP hG hI hE hJImpl L Ω K _ _ _ _ _ t x ht hx T' T
  obtain ⟨⟨C₁⟩, j2Impl, hValuationSubringGtPowerSeries⟩ := hJImpl Ω K x hx
  obtain ⟨C₀, -, -, hT, -⟩ := hValuationSubringGtPowerSeries C₁ C₁ (T.1 ∪ T'.1)
  obtain ⟨s₀, -, a1, a2, -⟩ := C₀.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
  obtain ⟨s₀', -, b1Impl, b2Impl, -⟩ := C₀.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
  obtain ⟨Φ₀, c1, c2⟩ := existsElimCondition a2 b2Impl
  obtain ⟨σ₀, hValuationGt, -⟩ := jLeFinrank hP hG ht c1 ∅
  refine ⟨ackBound L t s₀' s₀ σ₀ / finrank Ω⟮C₀.y⟯ C₀.F, fun C ι κ _ _ s s' Φ σ e e' h1 h2 hσ => ?_⟩
  obtain ⟨C', j₀, j, -, hMulLeAdd, hj⟩ := hValuationSubringGtPowerSeries C₀ C ∅
  obtain ⟨Φ', h3, h4⟩ := existsElimCondition (valueNeZero_120 (j : C.F →+* C'.F) h1.1) (valueNeZero_120 (j : C.F →+* C'.F) h2.1)
  obtain ⟨τ, hτ, -⟩ := jLeFinrank hP hG ht h3 ∅
  obtain ⟨p1, -, p3Impl, primrecGtPair⟩ := (hF L Ω _ t ht ι _ h3.1).2.2.2.2 _ (j₀ ∘ s₀) (Sub.linearMapIdentity_11 hMulLeAdd hj (a1.trans e.symm))
  obtain ⟨q1Impl, q2Impl, -, q4Impl⟩ := (hF L Ω _ t ht κ _ h4.1).2.2.2.2 _ (j₀ ∘ s₀') (Sub.linearMapIdentity_11 hMulLeAdd hj (b1Impl.trans e'.symm))
  have u := ArithmeticInterCondition_2.up hP hG hI hE ht (j2Impl C).1 hj h1 h2 h3 h4 hσ hτ
  have u₀ := ArithmeticInterCondition_2.up hP hG hI hE ht (j2Impl C₀).1 hMulLeAdd c1 c2 ((primrecGtPair _).1 h3) ((q4Impl _).1 h4) hValuationGt ((primrecGtPair _).2 _ hτ)
  have e : ackBound L t (j₀ ∘ s₀') (j₀ ∘ s₀) τ = ackBound L t (j ∘ s') (j ∘ s) τ := by
    simp only [ackBound, evalGt, p1, p3Impl, q1Impl, q2Impl]
    rfl
  have n₀ : (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (j2Impl C₀).2.ne'
  have n' : (finrank Ω⟮C'.y⟯ C'.F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (j2Impl C').2.ne'
  rw [e] at u₀
  rw [← mul_div_assoc, div_eq_iff n₀]
  apply mul_left_cancel₀ n'
  linear_combination (finrank Ω⟮C₀.y⟯ C₀.F : ℝ) * u - (finrank Ω⟮C.y⟯ C.F : ℝ) * u₀

theorem keyFlip : IndepFamCondition := by
  intro hP hG hI hJImpl L Ω K _ _ _ _ _ t x ht hx B hB D D'
  obtain ⟨⟨C₁⟩, j2Impl, hValuationSubringGtPowerSeries⟩ := hJImpl Ω K x hx
  have key : B = B.flip := by
    ext T' T
    obtain ⟨C, -, -, hT, -⟩ := hValuationSubringGtPowerSeries C₁ C₁ (T.1 ∪ T'.1)
    obtain ⟨s, -, a1, a2, -⟩ := C.lift T fun a ha => hT a (Finset.mem_union_left _ ha)
    obtain ⟨s', -, b1Impl, b2Impl, -⟩ := C.lift T' fun a ha => hT a (Finset.mem_union_right _ ha)
    obtain ⟨Φ, c1, c2⟩ := existsElimCondition a2 b2Impl
    obtain ⟨σ, hσ, -⟩ := jLeFinrank hP hG ht c1 ∅
    obtain ⟨σ', hσ', -⟩ := jLeFinrank hP hG ht c2 ∅
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (j2Impl C).2.ne') ((hB T' T C _ _ s s' Φ σ a1 b1Impl c1 c2 hσ).trans
      (((hI L Ω _ t ht _ s a2 _ s' Φ Φ σ σ' c1 c2 c1 c2 hσ).1 hσ').trans
        (hB T T' C _ _ s' s Φ σ' b1Impl a1 c2 c1 hσ').symm))
  exact LinearMap.congr_fun (LinearMap.congr_fun key D) D'

theorem algebraMapNeIff : FamQuantitativeCondition_4 := by
  intro k l hF hP hG L Ω K _ _ _ _ _ t x ht hx B hB C ι _ s hs
  have hC := k.aevalEqAlgebraMap
  have h0 : (![1, algebraMap Ω C.F t] : Fin 2 → C.F) ≠ 0 := Function.ne_iff.2 ⟨0, by simp⟩
  obtain ⟨Φ, c1, c2⟩ := existsElimCondition hs h0
  obtain ⟨σ, hσ, -⟩ := jLeFinrank hP hG ht c1 ∅
  have e := hB.ackBound C c1 c2 hσ
  rw [show algebraMap C.F K ∘ ![1, algebraMap Ω C.F t] = ![1, algebraMap Ω K t] by
    ext i; fin_cases i <;> simp [← IsScalarTower.algebraMap_apply]] at e
  have f1 := (hF L Ω _ t ht _ _ h0).1
  have hl : ∀ P : PlaceImpl Ω C.F, low ![1, algebraMap Ω C.F t] P = 0 := fun P => by
    obtain ⟨i, hi, h⟩ := (f1 P).2.2.1
    fin_cases i
    · exact h.symm.trans (P.valuationIdentityIffExp hC.unfoldVAdd)
    · exact h.symm.trans (hC.ratFunc Ω _ P t (by simpa using hi))
  have hh : ∀ P : PlaceImpl Ω C.F, affineHeightImpl L ![1, algebraMap Ω C.F t] t P = 1 := fun P => by
    have : ∀ b : FieldPointAbsoluteValueStrictData L t, detLog ![1, algebraMap Ω C.F t] P b.1 = max 1 (b.1 t) := fun b => by
      simp [detLog, hl, Finset.univ_fin2, P.valuationEqOne hC, P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
    simp only [affineHeightImpl, this, (l.redInProof_3 L Ω t ht).2.1, neg_neg]
  have hz : aMemB Ω ![1, algebraMap Ω C.F t] = 0 := Finsupp.ext fun P => by simp [(f1 P).1, hl]
  rw [ringHomBound, e, ← ((hF L Ω _ t ht ι s hs).2.2.2.1 σ hσ.1).1]
  simp [ackBound, hh, hz, EqnLocallyOpensToBaseData.asIdealEqP, Finsupp.sum]

end Arithmetic.Parshin.Inter
