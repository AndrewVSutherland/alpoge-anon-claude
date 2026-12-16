import P.TranscendenceValuations.ProjectiveLineMaps.CenterInvariant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.mvPolynomialInProof_2
open Polynomial NumberField Finset Module
open scoped Classical

private theorem subStrictBound_15 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) {a b a' b' : L} (ha : a ≠ 0)
    (hb : b ≠ 0) (h₁ : w (a' - a) < w a) (h₂ : w (b' - b) < w b) : w (a' / b' - a / b) < w (a / b) := by
  have expInProof_15 : 0 < w a := FinitePlace.pos_iff.2 ha
  have wbImpl : 0 < w b := FinitePlace.pos_iff.2 hb
  have hle : w b ≤ w b' := by
    have h := w.add_le b' (-(b' - b))
    rw [map_neg_eq_map, show b' + -(b' - b) = b by ring] at h
    rcases le_max_iff.1 h with h | h
    · exact h
    · exact absurd h₂ (not_lt.2 h)
  have hTransLeIdentity_7 : 0 < w b' := wbImpl.trans_le hle
  have hb' : b' ≠ 0 := FinitePlace.pos_iff.1 hTransLeIdentity_7
  have e : a' / b' - a / b = ((a' - a) * b + -(a * (b' - b))) / (b' * b) := by field_simp; ring
  have h := w.add_le ((a' - a) * b) (-(a * (b' - b)))
  rw [map_neg_eq_map, map_mul, map_mul] at h
  have h' : w ((a' - a) * b + -(a * (b' - b))) < w a * w b :=
    h.trans_lt (max_lt (mul_lt_mul_of_pos_right h₁ wbImpl) (mul_lt_mul_of_pos_left h₂ expInProof_15))
  rw [e, map_div₀, map_div₀, map_mul, div_lt_div_iff₀ (by positivity) wbImpl]
  calc _ < w a * w b * w b := mul_lt_mul_of_pos_right h' wbImpl
    _ ≤ w a * (w b' * w b) := by rw [mul_assoc]; gcongr

theorem subIff_29 : subIff → NumberFieldFinitePlaceCondition_38 → RelCardCondition → NumberFieldFinitePlaceCondition_37 → NumberFieldFinitePlaceCondition_28 := by
  intro p3Impl existsMaxImageEval relFilter finitePlacePosIffMap K L _ _ _ _ s w p D M c Y P Q f hp hw hM hD hc hY hP hQ h
  have wp : 0 < w (p : L) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hl : 0 ≤ -Real.log (w (p : L)) := neg_nonneg.2 (Real.log_nonpos wp.le hw.le)
  set l := -Real.log (w (p : L)) with hl'
  let H : L[X] → K → Prop := fun G x => w (G.eval (s x)) ≤ w (G.eval (f x) - G.eval (s x))
  obtain ⟨G, hG, hG0Impl, hG2Impl⟩ : ∃ G : L[X], G.natDegree ≤ c ∧ (∀ x ∈ Y, G.eval (s x) ≠ 0) ∧
      Y.card ≤ 2 * (Y.filter (H G)).card := by
    have hsub : Y ⊆ Y.filter (H P) ∪ Y.filter (H Q) := by
      intro x hx
      by_contra hn
      simp only [mem_union, mem_filter, hx, true_and, not_or, H, not_le] at hn
      exact absurd (subStrictBound_15 w (h x hx).1 (h x hx).2.1 hn.1 hn.2) (not_lt.2 (h x hx).2.2)
    have := (card_le_card hsub).trans (card_union_le _ _)
    rcases le_total (Y.filter (H P)).card (Y.filter (H Q)).card with hh | hh
    · exact ⟨Q, hQ, fun x hx => (h x hx).2.1, by omega⟩
    · exact ⟨P, hP, fun x hx => (h x hx).1, by omega⟩
  set Y₁ := Y.filter (H G) with hCoeffMemExpBound_2
  have hFilterSubsetIdentity_2 : Y₁ ⊆ Y := filter_subset _ _
  let rel : K → K → Prop := fun x a => w (s x - s a) ≤ w (f x - s x)
  have mvPolynomialLeCard := relFilter K Y₁ rel Y.card c hc hY hG2Impl (by
    intro T hT isPreconnectedInProof_12
    by_contra hn
    push Not at hn
    have inv := Function.leftInverse_invFun s.injective
    obtain ⟨z, hz, hlt⟩ := existsMaxImageEval L w G (T.image s) (fun z => f (Function.invFun s z))
      (by rw [card_image_of_injective _ s.injective]; omega)
      (by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        exact hG0Impl x (hFilterSubsetIdentity_2 (hT hx)))
      (by
        intro z hz z' hz' hNeInProof
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hz'
        simp only [inv x]
        exact not_le.1 (hn x hx a ha fun e => hNeInProof (by rw [e])))
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    simp only [inv x] at hlt
    exact absurd hlt (not_lt.2 (mem_filter.1 (hT hx)).2))
  let nu : K × K → ℕ := fun q => (Y.filter fun x =>
    ¬ subMemSubmodule w ![(s x - s q.1) / s (q.2 - q.1), 1] ![(f x - s q.1) / s (q.2 - q.1), 1] < 1).card
  obtain ⟨q, hq, hmax⟩ := exists_max_image Y.offDiag nu (by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < Y.card by omega)
    exact ⟨(a, b), mem_offDiag.2 ⟨ha, hb, hab⟩⟩)
  refine ⟨q.1, q.2 - q.1, sub_ne_zero.2 (mem_offDiag.1 hq).2.2.symm, ?_⟩
  let I : K → Finset K := fun a => Y₁.filter fun x => x ≠ a ∧ rel x a
  have hclosedInProof_2 : (0 : ℝ) ≤ (D : ℝ) / M := by positivity
  have loc : ∀ a ∈ Y₁, ((I a).card : ℝ) * l ≤ (2 * M + 1) * nu q * l + D / M * ∑ x ∈ Y, |Real.log (w (s x - s a))| := by
    intro a ha
    have hNeInProof : ∀ i ∈ I a, s i - s a ≠ 0 := fun i hi =>
      sub_ne_zero.2 fun e => (mem_filter.1 hi).2.1 (s.injective e)
    have := finitePlacePosIffMap L K w p D M (nu q) (I a) (fun x => s x - s a) hp hw hM hNeInProof
      (by
        intro i _ j _
        have e : (s i - s a) / (s j - s a) = s.toRatAlgHom ((i - a) / (j - a)) := by simp
        simp only [e]
        rw [minpoly.algHom_eq _ s.injective]
        exact (minpoly.natDegree_le _).trans hD)
      (by
        intro i hi
        have hi' := mem_filter.1 hi
        refine le_trans (card_le_card ?_) (hmax (a, i) (mem_offDiag.2 ⟨hFilterSubsetIdentity_2 ha, hFilterSubsetIdentity_2 hi'.1, hi'.2.1.symm⟩))
        intro j hj
        obtain ⟨hj, he⟩ := mem_filter.1 hj
        have hj' := mem_filter.1 hj
        have wi : 0 < w (s i - s a) := FinitePlace.pos_iff.2 (hNeInProof i hi)
        refine mem_filter.2 ⟨hFilterSubsetIdentity_2 hj'.1, ?_⟩
        simp only [map_sub]
        rw [(p3Impl L w _ _ 0).2.2.2.2 (by rw [map_div₀, he, div_self wi.ne']), ← sub_div, map_div₀, div_lt_one wi,
          not_lt, ← he, show s j - s a - (f j - s a) = -(f j - s j) by ring, map_neg_eq_map]
        exact hj'.2.2)
    refine this.trans ?_
    gcongr
    exact (filter_subset _ _).trans hFilterSubsetIdentity_2
  have logLeFinrank : ((Y₁ ×ˢ Y₁).filter fun z => z.1 ≠ z.2 ∧ rel z.1 z.2).card = ∑ a ∈ Y₁, (I a).card := by
    simp only [card_filter, I]
    rw [sum_product_right]
  have hCardEqBy_78 : (Y.card : ℝ) ^ 2 ≤ 64 * c * ∑ a ∈ Y₁, ((I a).card : ℝ) := by
    have : Y.card ^ 2 ≤ 64 * c * ∑ a ∈ Y₁, (I a).card := by rw [← logLeFinrank]; convert mvPolynomialLeCard
    exact_mod_cast this
  calc (Y.card : ℝ) ^ 2 * l ≤ (64 * c * ∑ a ∈ Y₁, ((I a).card : ℝ)) * l := by gcongr
    _ = 64 * c * ∑ a ∈ Y₁, ((I a).card : ℝ) * l := by rw [mul_assoc, sum_mul]
    _ ≤ 64 * c * ∑ a ∈ Y, ((2 * M + 1) * nu q * l + D / M * ∑ x ∈ Y, |Real.log (w (s x - s a))|) := by
      refine mul_le_mul_of_nonneg_left ((sum_le_sum loc).trans ?_) (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hFilterSubsetIdentity_2 fun _ _ _ => by positivity
    _ = _ := by
      rw [sum_add_distrib, sum_const, ← mul_sum, sum_comm, nsmul_eq_mul]
      simp only [nu]
      ring

end ProjectiveLineDynamics.mvPolynomialInProof_2
