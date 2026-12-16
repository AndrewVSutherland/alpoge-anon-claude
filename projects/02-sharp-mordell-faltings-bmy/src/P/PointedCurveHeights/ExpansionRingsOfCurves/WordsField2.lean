import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace wordsField

open Arithmetic.MilnorWood.Field (ValuationSubringAlgebraMapCondition)

theorem algebraMapEqC {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (c : F) (hc : c ≠ 0) :
    W.valuation (algebraMap F K c) = 1 := by
  have hu : IsUnit (⟨algebraMap F K c, hW c⟩ : W) := by
    refine ⟨⟨⟨_, hW c⟩, ⟨_, hW c⁻¹⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change algebraMap F K c * algebraMap F K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    · apply Subtype.ext
      change algebraMap F K c⁻¹ * algebraMap F K c = 1
      rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  exact (W.valuation_eq_one_iff _).mp hu

theorem valuationEqOne_71 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F) (hc : c ≠ 0)
    (h : W.valuation (s - algebraMap F K c) < 1) : W.valuation s = 1 := by
  have h1 := algebraMapEqC W hW c hc
  have h2 := Valuation.map_add_eq_of_lt_right (v := W.valuation) (x := s - algebraMap F K c)
    (y := algebraMap F K c) (by rwa [h1])
  rwa [sub_add_cancel, h1] at h2

theorem existsLinearMap {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c : F)
    (h : W.valuation (s - algebraMap F K c) < 1) : s ∈ W := by
  have := add_mem ((W.valuation_le_one_iff _).1 h.le) (hW c)
  rwa [sub_add_cancel] at this

theorem algebraMapIdentity_26 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s : K) (c d : F)
    (hc : W.valuation (s - algebraMap F K c) < 1)
    (hd : W.valuation (s - algebraMap F K d) < 1) : c = d := by
  by_contra hNeInProof
  have h := Valuation.map_sub_lt W.valuation hd hc
  have e : s - algebraMap F K d - (s - algebraMap F K c) = algebraMap F K (c - d) := by
    rw [map_sub]; ring
  rw [e, algebraMapEqC W hW _ (sub_ne_zero.mpr hNeInProof)] at h
  exact lt_irrefl _ h

theorem valuationLtOne_175 {F K : Type} [Field F] [Field K] [Algebra F K] (W : ValuationSubring K)
    (hW : ∀ c : F, algebraMap F K c ∈ W) (s g : K) (a b : F) (ha : a ≠ 0)
    (hs : W.valuation s = 1) (hsa : W.valuation (s - algebraMap F K a) < 1)
    (hsbImpl : W.valuation (s * g - algebraMap F K b) < 1) :
    W.valuation (g - algebraMap F K (b / a)) < 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have ha' : algebraMap F K a ≠ 0 := (map_ne_zero _).mpr ha
  have key : g - algebraMap F K (b / a) = s⁻¹ * ((s * g - algebraMap F K b) -
      algebraMap F K (b / a) * (s - algebraMap F K a)) := by
    rw [map_div₀]; field_simp; ring
  rw [key, map_mul, map_inv₀, hs, inv_one, one_mul]
  refine Valuation.map_sub_lt _ hsbImpl ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le ((W.valuation_le_one_iff _).2 (hW _))).trans_lt hsa

end wordsField

theorem wordsField : GenusConditionCondition_2 := by
  intro hB numInProof_5 hV F _ _ C x j hx
  classical
  obtain ⟨logHeightInProof_9, -, hG, e0, he0⟩ := hB.words' F C
  have valuationAlgebraMap_6 : TranscendentalFiniteDimensional F C.field := logHeightInProof_9.1
  have ht : ∃ t, (j t).order = 1 := hx.1
  have hPL := (hB.haveIPrime F C.field C.genus j hG ht).1
  obtain ⟨y0Impl, hy0, hDimensionField_2⟩ := hB.dimensionInProof_3 F C.field C.genus j hG ht
  obtain ⟨n, hn, hn0Impl⟩ : ∃ n : ℕ, (j y0Impl).order = -(n : ℤ) ∧ 0 < n :=
    ⟨(-(j y0Impl).order).toNat, by omega, by omega⟩
  obtain ⟨htrImpl, -, hA⟩ := numInProof_5 F C.field C.genus j hG ht y0Impl n hy0 hn hn0Impl
  have haffine := (hB.dimensionInProof_4 F C.field valuationAlgebraMap_6 y0Impl htrImpl).1.1
  have hFieldIdentity := hB.dimensionInProof_5 C.field (existsCharZeroIsAlgClosed_2 F y0Impl).toSubring haffine.isDedekindDomainInProof haffine.fraction
  have injectiveEval : Function.Injective j := j.toRingHom.injective
  have mem : ∀ f, Field.ValuationSubringAlgebraMapCondition j f → j f ∈ regularOff j :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  have off : ∀ f (a : regularOff j), j f = a.1 → Field.ValuationSubringAlgebraMapCondition j f := by
    intro f a h
    obtain ⟨f', hf', h'⟩ := (hPL a.1).1 a.2
    rwa [injectiveEval (h'.trans h.symm)] at hf'
  have hPx : ∀ f, f ∈ (e0 x).1 ↔ 0 ≤ (j f).order := by
    intro f
    rw [hx.2 f, ← he0 x]
    rfl
  have hNotLeIdentity_2 : y0Impl ∉ (e0 x).1 := by rw [hPx]; exact not_le.mpr hDimensionField_2
  have hWNeTop_2 : ∀ W ∈ maximalIdealEqLog F C.field, W ≠ ⊤ := by
    rintro W ⟨-, hW2Impl⟩ rfl
    obtain ⟨c, hc⟩ := hW2Impl y0Impl (ValuationSubring.mem_top _)
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at hc
    rcases hc with hc | hc
    · rw [sub_eq_zero] at hc
      rw [hc] at hNotLeIdentity_2
      exact hNotLeIdentity_2 ((e0 x).2.1 c)
    · exact hc (ValuationSubring.mem_top _)
  have key : ∀ W : ValuationSubring C.field, (∀ f, Field.ValuationSubringAlgebraMapCondition j f → f ∈ W) →
      ∀ g ∈ W, ∃ s, Field.ValuationSubringAlgebraMapCondition j s ∧ W.valuation s = 1 ∧ Field.ValuationSubringAlgebraMapCondition j (s * g) := by
    intro W hW g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      (hFieldIdentity.2.2 W (fun f hf => hW f ((hA f).1 hf))).1 g hg
    exact ⟨s, (hA s).1 hs, hs1, (hA _).1 hsg⟩
  have hvalImpl : ∀ (y : C.Point) (χ : regularOff j →ₐ[F] F), ExpCondition_5 j y χ ↔
      ∀ f (hf : Field.ValuationSubringAlgebraMapCondition j f),
        (e0 y).1.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
    intro y χ
    have hvImpl := (hV F C y.valuationLtOne_4 (e0 y).1 (he0 y)).1
    constructor
    · intro h f hf
      exact (hvImpl _).1 (h f ⟨j f, mem f hf⟩ rfl)
    · intro h f a hfaImpl
      have hf := off f a hfaImpl
      obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext hfaImpl.symm
      exact (hvImpl _).2 (h f hf)
  have U1Impl : ∀ (y : C.Point) (χ χ' : regularOff j →ₐ[F] F),
      ExpCondition_5 j y χ → ExpCondition_5 j y χ' → χ = χ' := by
    intro y χ χ' h h'
    rw [hvalImpl] at h h'
    refine AlgHom.ext fun a => ?_
    obtain ⟨f, hf, hfaImpl⟩ := (hPL a.1).1 a.2
    obtain rfl : a = ⟨j f, mem f hf⟩ := Subtype.ext hfaImpl.symm
    exact wordsField.algebraMapIdentity_26 _ (e0 y).2.1 f _ _ (h f hf) (h' f hf)
  have xLeY : ∀ (W W' : ValuationSubring C.field) (χ : regularOff j →ₐ[F] F),
      (∀ c : F, algebraMap F _ c ∈ W) → (∀ c : F, algebraMap F _ c ∈ W') →
      (∀ f (hf : Field.ValuationSubringAlgebraMapCondition j f), W.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      (∀ f (hf : Field.ValuationSubringAlgebraMapCondition j f), W'.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1) →
      W ≤ W' := by
    intro W W' χ hW hW' h h' g hg
    obtain ⟨s, hs, hs1, hsg⟩ :=
      key W (fun f hf => wordsField.existsLinearMap W hW f _ (h f hf)) g hg
    have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
      intro h0
      have := h s hs
      rw [h0, map_zero, sub_zero, hs1] at this
      exact lt_irrefl _ this
    have hs1' := wordsField.valuationEqOne_71 W' hW' s _ ha (h' s hs)
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs1
    have hMulEqWordsField : s * g ∈ W' := wordsField.existsLinearMap W' hW' _ _ (h' _ hsg)
    rw [← W'.valuation_le_one_iff] at hMulEqWordsField ⊢
    have e : g = s * g * s⁻¹ := by
      rw [mul_comm s g, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [e, map_mul, map_inv₀, hs1', inv_one, mul_one]
    exact hMulEqWordsField
  let ψ : existsCharZeroIsAlgClosed_2 F y0Impl →ₐ[F] regularOff j :=
    (j.comp (existsCharZeroIsAlgClosed_2 F y0Impl).val).codRestrict (regularOff j)
      (fun a => mem a.1 ((hA a.1).1 a.2))
  have hBallMembership_8 : Function.Bijective ψ := by
    refine ⟨fun a b h => Subtype.ext (injectiveEval (a₁ := a.1) (a₂ := b.1) (congrArg Subtype.val h)),
      fun a => ?_⟩
    obtain ⟨f, hf, hfaImpl⟩ := (hPL a.1).1 a.2
    exact ⟨⟨f, (hA f).2 hf⟩, Subtype.ext hfaImpl⟩
  let hEvalIdentity_13 := AlgEquiv.ofBijective ψ hBallMembership_8
  have E1Impl : ∀ y : C.Point, y ≠ x → ∃ χ, ExpCondition_5 j y χ := by
    intro y hyx
    have isOpenInProof_31 : ∀ c : F, algebraMap F _ c ∈ (e0 y).1 := (e0 y).2.1
    have hInc := (e0 y).2.2
    have hNeInProof : (e0 y).1 ≠ (e0 x).1 := fun h => hyx (e0.injective (Subtype.ext h))
    have hcoImpl := ((hB.dimensionInProof_8 F C.field valuationAlgebraMap_6).2.2.2 (e0 y).1 isOpenInProof_31).1 (hWNeTop_2 _ (e0 y).2)
    have hnle : ¬ (e0 y).1 ≤ (e0 x).1 :=
      fun h => hWNeTop_2 _ (e0 x).2 (hcoImpl.2.2 _ (lt_of_le_of_ne h hNeInProof))
    obtain ⟨z, hzWImpl, hzx⟩ := SetLike.not_le_iff_exists.mp hnle
    have hz : (j z).order < 0 := by rw [hPx] at hzx; exact not_le.mp hzx
    have hsub : ∀ f, Field.ValuationSubringAlgebraMapCondition j f → f ∈ (e0 y).1 := fun f hf => hf _ isOpenInProof_31 ⟨z, hzWImpl, hz⟩
    let W := (e0 y).1
    let ι : F →+* W := (algebraMap F C.field).codRestrict W isOpenInProof_31
    let r := IsLocalRing.residue W
    have hbij : Function.Bijective (r.comp ι) := by
      refine ⟨(r.comp ι).injective, fun q => ?_⟩
      obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective q
      obtain ⟨c, hc⟩ := hInc w.1 w.2
      refine ⟨c, Ideal.Quotient.eq.2 ?_⟩
      rw [W.valuation_lt_one_iff]
      change W.valuation (algebraMap F _ c - w.1) < 1
      rw [Valuation.map_sub_swap]
      exact hc
    let σ := RingEquiv.ofBijective (r.comp ι) hbij
    let ρ : W →+* F := σ.symm.toRingHom.comp r
    have hρ : ∀ w : W, W.valuation (w.1 - algebraMap F _ (ρ w)) < 1 := by
      intro w
      have h1 : r (ι (ρ w)) = r w := σ.apply_symm_apply (r w)
      have h2 := (W.valuation_lt_one_iff _).1 (Ideal.Quotient.eq.1 h1)
      rw [Valuation.map_sub_swap]
      exact h2
    let inc : existsCharZeroIsAlgClosed_2 F y0Impl →+* W :=
      ((existsCharZeroIsAlgClosed_2 F y0Impl).val : existsCharZeroIsAlgClosed_2 F y0Impl →+* C.field).codRestrict W
        (fun a => hsub a.1 ((hA a.1).1 a.2))
    let subalgebraInc : regularOff j →+* F := ρ.comp (inc.comp hEvalIdentity_13.symm.toAlgHom.toRingHom)
    let χ : regularOff j →ₐ[F] F :=
      { subalgebraInc with
        commutes' := fun c => by
          change ρ (inc (hEvalIdentity_13.symm (algebraMap F _ c))) = c
          rw [AlgEquiv.commutes]
          exact σ.symm_apply_apply c }
    refine ⟨χ, (hvalImpl y χ).2 fun f hf => ?_⟩
    have e : hEvalIdentity_13.symm ⟨j f, mem f hf⟩ = ⟨f, (hA f).2 hf⟩ := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change W.valuation (f - algebraMap F _ (ρ (inc (hEvalIdentity_13.symm ⟨j f, mem f hf⟩)))) < 1
    rw [e]
    exact hρ ⟨f, hsub f hf⟩
  have E2 : ∀ χ : regularOff j →ₐ[F] F, ∃ y : C.Point, y ≠ x ∧ ExpCondition_5 j y χ := by
    intro χ
    let hBallIdentity : existsCharZeroIsAlgClosed_2 F y0Impl →ₐ[F] F := χ.comp ψ
    obtain ⟨B, hAB, himgImpl⟩ := Ideal.image_subset_nonunits_valuationSubring
      (A := (existsCharZeroIsAlgClosed_2 F y0Impl).toSubring) (RingHom.ker (hBallIdentity : existsCharZeroIsAlgClosed_2 F y0Impl →+* F))
      (RingHom.ker_ne_top _)
    have isOpenInProof_33 : ∀ c : F, algebraMap F _ c ∈ B :=
      fun c => hAB ((existsCharZeroIsAlgClosed_2 F y0Impl).algebraMap_mem c)
    have valuationAlgebraMap_5 : ∀ f (hf : Field.ValuationSubringAlgebraMapCondition j f),
        B.valuation (f - algebraMap F _ (χ ⟨j f, mem f hf⟩)) < 1 := by
      intro f hf
      rw [← ValuationSubring.mem_nonunits_iff]
      refine himgImpl ⟨(⟨f, (hA f).2 hf⟩ - algebraMap F (existsCharZeroIsAlgClosed_2 F y0Impl) (χ ⟨j f, mem f hf⟩) :
        existsCharZeroIsAlgClosed_2 F y0Impl), ?_, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub]
      change hBallIdentity ⟨f, _⟩ - hBallIdentity (algebraMap F _ _) = 0
      rw [AlgHom.commutes, sub_eq_zero]
      rfl
    have hValuationEqBy_51 : ∀ g ∈ B, ∃ c : F, B.valuation (g - algebraMap F _ c) < 1 := by
      intro g hg
      obtain ⟨s, hs, hs1, hsg⟩ :=
        key B (fun f hf => wordsField.existsLinearMap B isOpenInProof_33 f _ (valuationAlgebraMap_5 f hf)) g hg
      have ha : χ ⟨j s, mem s hs⟩ ≠ 0 := by
        intro h0
        have := valuationAlgebraMap_5 s hs
        rw [h0, map_zero, sub_zero, hs1] at this
        exact lt_irrefl _ this
      exact ⟨_, wordsField.valuationLtOne_175 B isOpenInProof_33 s g _ _ ha hs1 (valuationAlgebraMap_5 s hs) (valuationAlgebraMap_5 _ hsg)⟩
    let y := e0.symm ⟨B, isOpenInProof_33, hValuationEqBy_51⟩
    have hy : (e0 y).1 = B := by simp [y]
    refine ⟨y, fun h => ?_, (hvalImpl y χ).2 (by rw [hy]; exact valuationAlgebraMap_5)⟩
    have : y0Impl ∈ (e0 x).1 := by
      rw [← h, hy]; exact hAB ((hA y0Impl).2 hy0)
    exact hNotLeIdentity_2 this
  have U2Impl : ∀ (y y' : C.Point) (χ : regularOff j →ₐ[F] F),
      ExpCondition_5 j y χ → ExpCondition_5 j y' χ → y = y' := by
    intro y y' χ h h'
    rw [hvalImpl] at h h'
    exact e0.injective (Subtype.ext (le_antisymm (xLeY _ _ χ (e0 y).2.1 (e0 y').2.1 h h')
      (xLeY _ _ χ (e0 y').2.1 (e0 y).2.1 h' h)))
  choose fwd hfwdImpl using fun y : {y : C.Point // y ≠ x} => E1Impl y.1 y.2
  refine ⟨Equiv.ofBijective fwd ⟨fun a b hab => Subtype.ext
    (U2Impl _ _ _ (hfwdImpl a) (by rw [hab]; exact hfwdImpl b)), fun χ => ?_⟩,
    fun y χ => ⟨fun h => U1Impl _ _ _ h (hfwdImpl y), fun h => by rw [h]; exact hfwdImpl y⟩⟩
  obtain ⟨y, hyx, hy⟩ := E2 χ
  exact ⟨⟨y, hyx⟩, U1Impl _ _ _ (hfwdImpl _) hy⟩

end Arithmetic.SmoothCurve
