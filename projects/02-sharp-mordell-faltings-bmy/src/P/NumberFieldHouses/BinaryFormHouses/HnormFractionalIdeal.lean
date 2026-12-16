import P.NumberFieldHouses.BinaryFormHouses.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open scoped nonZeroDivisors

namespace NumberFieldInfinitePlaceCondition_14
variable {F : Type} [Field F] [NumberField F]

theorem houseLeR (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem mulLeAdd_45 (w : InfinitePlace F) (a b c : F) : w (a - b * c) ≤ w a + w b * w c := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub, map_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_mul])

theorem logBound_76 (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : varLocalHeight x ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

theorem logBound_375 (x y : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B * max 1 (house (y : F))) :
    varLocalHeight x ≤ Real.log B + varLocalHeight y := by
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  calc varLocalHeight x ≤ Real.log (B * max 1 (house (y : F))) :=
        logBound_76 x (one_le_mul_of_one_le_of_one_le hB hy) h
    _ = Real.log B + varLocalHeight y := Real.log_mul (by linarith) (by linarith)

theorem idealNeFractionalIdeal (x y : 𝓞 F) (hx : x ≠ 0) (hμ : 0 < finrankExp F)
    (hN : Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logInProof_25 F) :
    ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 ∧
      ((FractionalIdeal.absNorm ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
        ∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult := by
  refine ⟨?_, ?_⟩
  · rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    intro h
    have hmem : x ∈ (Ideal.span {x, y} : Ideal (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hmem
    exact hx hmem
  · rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    push_cast
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {x, y}))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc ((Ideal.absNorm (Ideal.span {x, y}) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * logInProof_25 F) :=
            (Real.log_le_iff_le_exp hpos).1 hN
        _ = (3 * finrankExp F) ^ finrank ℚ F := by
            rw [logInProof_25, ← Real.log_pow, Real.exp_log (by positivity)]

end NumberFieldInfinitePlaceCondition_14

open NumberFieldInfinitePlaceCondition_14 in
theorem hnormFractionalIdeal (hB : NumberFieldFractionalIdealCondition) (hR : NumberFieldInfinitePlaceCondition) (hC : NumberFieldLogCondition_3) : NumberFieldInfinitePlaceCondition_14 := by
  intro F _ _ x y hx hx1 hN
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  obtain ⟨hI0, hnorm⟩ := idealNeFractionalIdeal x y hx (by linarith) hN
  obtain ⟨u, hIntegerIdentity_2, hu⟩ := hB F _ (fun _ => 3 * finrankExp F) hI0 (fun _ => by positivity) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hIntegerIdentity_2
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hMI
  obtain ⟨c, hc⟩ := hR F t x hx
  set μ := finrankExp F with fractionalIdeal_5
  have hM : ∀ w : InfinitePlace F, 3 * μ ^ 2 ≤ w (M : F) ∧ w (M : F) ≤ 9 * μ ^ 2 := fun w => by
    have := hu w
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hℓ : logInProof_25 F = Real.log (3 * μ) := rfl
  refine ⟨s + c * y, t - c * x, M, by rw [← hst]; ring, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    rintro rfl
    have := (hM w₀).1
    simp only [map_zero] at this
    nlinarith
  · have h9Impl : house (M : F) ≤ (3 * μ) ^ 2 :=
      houseLeR _ (by positivity) fun w => (hM w).2.trans (by nlinarith)
    calc varLocalHeight M ≤ Real.log ((3 * μ) ^ 2) := logBound_76 M (one_le_pow₀ (by linarith)) h9Impl
      _ = 2 * logInProof_25 F := by rw [Real.log_pow, hℓ]; norm_num
  · have ht : house (((t - c * x : 𝓞 F)) : F) ≤ (3 * μ) * max 1 (house (x : F)) :=
      houseLeR _ (by positivity) fun w => (hc w).trans (by
        have h1 : w (x : F) ≤ max 1 (house (x : F)) := (houseBound w _).trans (le_max_right _ _)
        have h2 : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)])
    have := logBound_375 (t - c * x) x (by linarith) ht
    rw [hℓ]; linarith
  · have key : ∀ w : InfinitePlace F, w ((s + c * y : 𝓞 F) : F) ≤ 9 * μ ^ 2 + μ * w (y : F) := fun w => by
      have e : ((s + c * y : 𝓞 F) : F) * (x : F) = (M : F) - ((t - c * x : 𝓞 F) : F) * (y : F) := by
        rw [← hst]; push_cast; ring
      have hmul : w (((s + c * y : 𝓞 F) : F) * (x : F)) =
          w ((s + c * y : 𝓞 F) : F) * w (x : F) := by
        simp only [← InfinitePlace.norm_embedding_eq, map_mul]
      have hy0 : 0 ≤ w (y : F) := (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq w _)
      have h1 : w ((s + c * y : 𝓞 F) : F) * w (x : F) ≤ 9 * μ ^ 2 + μ * w (x : F) * w (y : F) := by
        rw [← hmul, e]
        refine (mulLeAdd_45 w _ _ _).trans ?_
        nlinarith [(hM w).2, mul_le_mul_of_nonneg_right (hc w) hy0]
      have hHouse_8 := hx1 w
      rcases le_or_gt (w ((s + c * y : 𝓞 F) : F) - μ * w (y : F)) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left hHouse_8 h.le]
    have hs : house (((s + c * y : 𝓞 F)) : F) ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) := by
      refine houseLeR _ (by positivity) fun w => (key w).trans ?_
      have h1 : w (y : F) ≤ max 1 (house (y : F)) := (houseBound w _).trans (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
      calc 9 * μ ^ 2 + μ * w (y : F) ≤ (9 * μ ^ 2 + μ) * max 1 (house (y : F)) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)]
        _ ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have := logBound_375 (s + c * y) y (one_le_pow₀ (by linarith)) hs
    rw [Real.log_pow, ← hℓ] at this
    push_cast at this
    linarith

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl
