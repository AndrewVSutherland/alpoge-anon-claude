import P.CurvesOverFunctionFields.CurveUltraproducts.Frames

noncomputable section

namespace Arithmetic.Parshin.UnivFilterCondition

open FunctionFieldCurves Filter

namespace EventuallyConstEventuallyAndTheory

theorem bIff {I : Type} {l : Filter I} [l.NeBot] {A : I → Prop} {B : Prop}
    (h : ∀ᶠ i in l, (A i ↔ B)) : (∀ᶠ i in l, A i) ↔ B := by
  refine ⟨fun hA => ?_, fun hB => h.mono fun i hi => hi.2 hB⟩
  obtain ⟨i, h1, h2⟩ := (hA.and h).exists
  exact h2.1 h1

theorem iffMonoIffOfTrue {I : Type} (U : Ultrafilter I) {A : I → Prop} {B : Prop}
    (h : (∀ᶠ i in U, A i) ↔ B) : ∀ᶠ i in U, (A i ↔ B) := by
  by_cases hB : B
  · exact (h.2 hB).mono fun i hi => iff_of_true hi hB
  · have hn : ∀ᶠ i in U, ¬A i := Ultrafilter.eventually_not.2 (mt h.1 hB)
    exact hn.mono fun i hi => iff_of_false hi hB

theorem finsuppAddApply {k F : Type} [Field k] [Field F] [Algebra k F] (P : PlaceImpl k F) {n : ℤ} {a : F}
    (ha : a ∈ P.R) (hn : n ≤ 0) : P.oneLeFinrank n a := by
  refine Or.inr ?_
  unfold PlaceImpl.valuationIdentity
  simp only [ha, ↓reduceIte]
  exact hn.trans (Int.natCast_nonneg _)

theorem rangeMembership_50 {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) {s : ℕ}
    (b : Fin s → k) : AnalyticOnNhdSubfieldCondition X b ↔ Function.Injective b ∧ 2 ≤ s ∧
      (∀ y : PlaceImpl k K, y.oneLeFinrank 0 X.x → X.K y ≠ 0 → y.val X.x ∈ Set.range b) ∧
      ∀ y : PlaceImpl k K, y.oneLeFinrank (-1) X.x :=
  ⟨fun h => ⟨h.inj, h.two, h.hasDerivAtEqEta, h.inf⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end EventuallyConstEventuallyAndTheory

open EventuallyConstEventuallyAndTheory in
theorem injectiveInProof_131 : ModelConditionCondition_11 := by
  intro hL hC I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ subfieldInProof_129 X₀ X sp hx hspImpl s b
  obtain ⟨hK, hEventuallyConst, -⟩ := hC I U k₀ F₀ k F φ Φ subfieldInProof_129 X₀ X sp hx hspImpl
  have hinj : ∀ᶠ i in U, (Function.Injective (fun j => φ i (b j)) ↔ Function.Injective b) := by
    have h2 : ∀ᶠ i in U, ∀ p : Fin s × Fin s, (φ i (b p.1) = φ i (b p.2) ↔ b p.1 = b p.2) :=
      eventually_all.2 fun p => subfieldInProof_129.const.valuationIff_9 (b p.1) (b p.2)
    filter_upwards [h2] with i hi
    exact ⟨fun h j j' e => h ((hi (j, j')).2 e), fun h j j' e => h ((hi (j, j')).1 e)⟩
  have isDedekindDomainHeightOneSpectrum_8 : (∀ᶠ i in U, ∀ y : PlaceImpl k (F i), y.oneLeFinrank 0 (X i).x → (X i).K y ≠ 0 →
      y.val (X i).x ∈ Set.range (fun j => φ i (b j))) ↔
      ∀ y : PlaceImpl k₀ F₀, y.oneLeFinrank 0 X₀.x → X₀.K y ≠ 0 → y.val X₀.x ∈ Set.range b := by
    constructor
    · intro h P hP hKP
      have h1 : ∀ᶠ i in (U : Filter I), P.val X₀.x ∈ Set.range b := by
        filter_upwards [h, hx, hspImpl.ge P 0 X₀.x, hK P, hspImpl.val P X₀.x,
          eventually_all.2 fun j => subfieldInProof_129.const.valuationIff_9 (P.val X₀.x) (b j)] with i hi hxi hgeImpl hIndexEqSubgroup hvImpl heq
        obtain ⟨j, hj⟩ := hi (sp i P) (by rw [hxi]; exact hgeImpl.2 hP) (by rw [hIndexEqSubgroup]; exact hKP)
        rw [hxi, hvImpl] at hj
        exact ⟨j, ((heq j).1 hj.symm).symm⟩
      exact h1.exists.elim fun _ h => h
    · intro h0
      filter_upwards [hEventuallyConst, hx, (eventually_all_finset X₀.K.support).2 fun P _ => hspImpl.ge P 0 X₀.x,
        (eventually_all_finset X₀.K.support).2 fun P _ => hspImpl.val P X₀.x] with i h1 hxi h2 h3
      intro y hy hIsIntegralIdentity_5
      obtain ⟨P, hP, rfl⟩ := h1 y hIsIntegralIdentity_5
      have errInProof_14 : P ∈ X₀.K.support := Finsupp.mem_support_iff.2 hP
      rw [hxi] at hy ⊢
      obtain ⟨j, hj⟩ := h0 P ((h2 P errInProof_14).1 hy) hP
      exact ⟨j, by rw [h3 P errInProof_14, ← hj]⟩
  have hinf : (∀ᶠ i in U, ∀ y : PlaceImpl k (F i), y.oneLeFinrank (-1) (X i).x) ↔ ∀ y : PlaceImpl k₀ F₀, y.oneLeFinrank (-1) X₀.x := by
    constructor
    · intro h P
      have h1 : ∀ᶠ i in (U : Filter I), P.oneLeFinrank (-1) X₀.x := by
        filter_upwards [h, hx, hspImpl.ge P (-1) X₀.x] with i hi hxi hgeImpl
        exact hgeImpl.1 (hxi ▸ hi (sp i P))
      exact h1.exists.elim fun _ h => h
    · intro h0
      have : ∀ i, Nonempty (PlaceImpl k (F i)) := fun i => @Infinite.nonempty _ (hL.ratFunc_8 k (F i))
      refine filterUpwardsEpsilon U (fun i (y : PlaceImpl k (F i)) => y.oneLeFinrank (-1) (X i).x) fun Q => ?_
      rcases hspImpl.all Q with transcendentalAlgebraMap_9 | ⟨P, hP⟩
      · filter_upwards [transcendentalAlgebraMap_9 X₀.x, hx] with i h1 h2
        rw [h2]
        exact finsuppAddApply (Q i) h1 (by norm_num)
      · filter_upwards [hP, hx, hspImpl.ge P (-1) X₀.x] with i h1 h2 h3
        rw [h1, h2]
        exact h3.2 (h0 P)
  refine ⟨iffMonoIffOfTrue U ?_, fun h => eventually_all.2 fun j => ?_⟩
  · simp only [rangeMembership_50, eventually_and, eventually_const]
    rw [bIff hinj, isDedekindDomainHeightOneSpectrum_8, hinf]
  · rcases h j with ⟨n, hn⟩ | ⟨y, hy0, hIsIntegralIdentity, hyv⟩
    · filter_upwards [subfieldInProof_129.const.natCast n] with i hi
      exact Or.inl ⟨n, by rw [hn, hi]⟩
    · filter_upwards [hx, hspImpl.ge y 0 X₀.x, hK y, hspImpl.val y X₀.x] with i h1 h2 h3 h4
      exact Or.inr ⟨sp i y, by rw [h1]; exact h2.2 hy0, by rw [h3]; exact hIsIntegralIdentity, by rw [h1, h4, hyv]⟩

end Arithmetic.Parshin.UnivFilterCondition
