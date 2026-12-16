module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace ArithmeticVariantsCondition_91

section FiniteDimensionalSubalgebraCondition

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem vAddEqZero_5 : vAdd w (1 : L) = 0 := by
  simp [vAdd]

theorem vAddIdentity_2 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd w (x * y) = vAdd w x + vAdd w y := by
  unfold vAdd
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem vAddIdentity_3 {x : L} (hx : x ≠ 0) (n : ℕ) : vAdd w (x ^ n) = n * vAdd w x := by
  induction n with
  | zero => simp [vAddEqZero_5]
  | succ n ih =>
    rw [pow_succ, vAddIdentity_2 w (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem vAddIdentity_4 {x : L} (hx : x ≠ 0) : vAdd w x⁻¹ = -vAdd w x := by
  have h := vAddIdentity_2 w hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, vAddEqZero_5] at h
  omega

theorem vAddIdentity_15 (x : L) : vAdd w (-x) = vAdd w x := by
  unfold vAdd
  rw [Valuation.map_neg]

theorem vAddIdentity_5 {ι : Type} (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    vAdd w (∏ i ∈ s, f i) = ∑ i ∈ s, vAdd w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [vAddEqZero_5]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      vAddIdentity_2 w (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem vAddNonneg (n : ℕ) : 0 ≤ vAdd w (n : L) := by
  have h := w.valuation_le_one (K := L) (n : 𝓞 L)
  push_cast at h
  unfold vAdd
  by_cases hn : (n : L) = 0
  · simp [hn]
  · have := (WithZero.log_le_log ((Valuation.ne_zero_iff _).2 hn) one_ne_zero).2 h
    rw [WithZero.log_one] at this
    omega

theorem minLeVAdd_5 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (vAdd w x) (vAdd w y) ≤ vAdd w (x + y) := by
  have hvImpl := Valuation.map_add (w.valuation L) x y
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold vAdd
  rcases le_total (w.valuation L x) (w.valuation L y) with h | h
  · rw [max_eq_right h] at hvImpl
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hy)).2 hvImpl
    exact le_trans (min_le_right _ _) (by omega)
  · rw [max_eq_left h] at hvImpl
    have := (WithZero.log_le_log (h0 _ hxy) (h0 _ hx)).2 hvImpl
    exact le_trans (min_le_left _ _) (by omega)

theorem addNeVAdd {x y : L} (hx : x ≠ 0) (hy : y = 0 ∨ vAdd w x < vAdd w y) :
    x + y ≠ 0 ∧ vAdd w (x + y) = vAdd w x := by
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have hlt := hy.resolve_left hy0
  have h0 : ∀ z : L, z ≠ 0 → w.valuation L z ≠ 0 := fun z hz => (Valuation.ne_zero_iff _).2 hz
  unfold vAdd at hlt
  have hvImpl : w.valuation L y < w.valuation L x :=
    (WithZero.log_lt_log (h0 _ hy0) (h0 _ hx)).1 (by omega)
  have heq := Valuation.map_add_eq_of_lt_left (w.valuation L) hvImpl
  refine ⟨fun h => h0 _ hx ?_, ?_⟩
  · rw [← heq, h, map_zero]
  · unfold vAdd
    rw [heq]

def VAddCondition_4 (m : ℤ) (x : L) : Prop := x = 0 ∨ m < 3 * vAdd w x

variable {w}

theorem VAddCondition_4.mono {m n : ℤ} {x : L} (h : VAddCondition_4 w m x) (hnm : n ≤ m) : VAddCondition_4 w n x :=
  h.imp_right fun h => by omega

theorem VAddCondition_4.add {m : ℤ} {x y : L} (hx : VAddCondition_4 w m x) (hy : VAddCondition_4 w m y) :
    VAddCondition_4 w m (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  by_cases hx0 : x = 0
  · subst hx0
    simpa using hy
  by_cases hy0 : y = 0
  · subst hy0
    simpa using hx
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  have h := minLeVAdd_5 w hx0 hy0 hxy
  right
  rcases min_choice (vAdd w x) (vAdd w y) with hm | hm <;> rw [hm] at h <;> omega

theorem VAddCondition_4.existsCharZeroIsAlgClosed {m : ℤ} {x : L} (hx : VAddCondition_4 w m x) : VAddCondition_4 w m (-x) := by
  unfold VAddCondition_4 at hx ⊢
  rwa [neg_eq_zero, vAddIdentity_15]

theorem VAddCondition_4.intermediateFieldGt {m : ℤ} {x y : L} (hx : VAddCondition_4 w m x) (hy : VAddCondition_4 w m y) :
    VAddCondition_4 w m (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.existsCharZeroIsAlgClosed

theorem VAddCondition_4.mul {m n : ℤ} {x y : L} (hx : VAddCondition_4 w m x) (hy : VAddCondition_4 w n y) :
    VAddCondition_4 w (m + n) (x * y) := by
  by_cases hx0 : x = 0
  · simp [VAddCondition_4, hx0]
  by_cases hy0 : y = 0
  · simp [VAddCondition_4, hy0]
  have h1 := hx.resolve_left hx0
  have h2 := hy.resolve_left hy0
  right
  rw [vAddIdentity_2 w hx0 hy0]
  omega

theorem VAddCondition_4.mulNeZeroMulMem {m : ℤ} {c x : L} (hc : c ≠ 0 ∧ vAdd w c = 0)
    (hx : VAddCondition_4 w m x) : VAddCondition_4 w m (c * x) := by
  by_cases hx0 : x = 0
  · simp [VAddCondition_4, hx0]
  right
  rw [vAddIdentity_2 w hc.1 hx0, hc.2]
  have := hx.resolve_left hx0
  omega

theorem cNeVAdd_2 (h2 : vAdd w (2 : L) = 0) (h3 : vAdd w (3 : L) = 0) {c : L} (i j : ℕ)
    (hc : c = 2 ^ i * 3 ^ j) : c ≠ 0 ∧ vAdd w c = 0 := by
  subst hc
  refine ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero), ?_⟩
  rw [vAddIdentity_2 w (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ three_ne_zero),
    vAddIdentity_3 w two_ne_zero, vAddIdentity_3 w three_ne_zero, h2, h3]
  simp

theorem xDistinct {c : L} (hc : c ≠ 0 ∧ vAdd w c = 0) : c⁻¹ ≠ 0 ∧ vAdd w c⁻¹ = 0 :=
  ⟨inv_ne_zero hc.1, by rw [vAddIdentity_4 w hc.1, hc.2, neg_zero]⟩

end FiniteDimensionalSubalgebraCondition

section Curves

theorem szpiroConjectureSharpEqRoot {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (x : K) :
    twoCubic W x = 4 * (x + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (x + W.b₂ / 12) - W.c₆ / 216 := by
  rw [twoCubic, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

theorem pIdentity_13 {K : Type} [Field K] {W : WeierstrassCurve K} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at h ⊢
  rw [h]

theorem xRepEqTwoCubic {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hx : P.xRep 0 ≠ Q.xRep 0) :
    2 * (P.xRep 0 - Q.xRep 0) ^ 2 *
        ((P + Q).xRep 0 + (P - Q).xRep 0 + 2 * P.xRep 0 + 2 * Q.xRep 0 + W.b₂ / 2) =
      twoCubic W (P.xRep 0) + twoCubic W (Q.xRep 0) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact absurd rfl hQ
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
  rw [sub_eq_add_neg (Affine.Point.some x₁ y₁ h₁), Affine.Point.neg_some,
    Affine.Point.add_of_X_ne hx, Affine.Point.add_of_X_ne hx]
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Affine.addX, Affine.slope_of_X_ne hx,
    Affine.negY, twoCubic, b₂, b₄, b₆]
  have e₁ := (Affine.equation_iff _ _).1 h₁.1
  have e₂ := (Affine.equation_iff _ _).1 h₂.1
  have hD : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
  have hl : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ hD
  have hl' : (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) =
      y₁ - (-y₂ - W.a₁ * x₂ - W.a₃) := div_mul_cancel₀ _ hD
  linear_combination 4 * e₁ + 4 * e₂ +
    (2 * ((y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) + (y₁ - y₂)) + 2 * W.a₁ * (x₁ - x₂)) * hl +
    (2 * ((y₁ - (-y₂ - W.a₁ * x₂ - W.a₃)) / (x₁ - x₂) * (x₁ - x₂) +
      (y₁ - (-y₂ - W.a₁ * x₂ - W.a₃))) + 2 * W.a₁ * (x₁ - x₂)) * hl'

variable {L : Type} [Field L] [NumberField L]

theorem xRepEqAlgebraMap {W : WeierstrassCurve L} {T : AlgebraMapCarrier W}
    (hT : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, pointsAlgebraicClosure W σ T = T) :
    ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x := by
  rcases T with _ | ⟨X, Y, h⟩
  · exact ⟨1, by rw [map_one]; rfl⟩
  have hfix : ∀ σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L, σ X = X := by
    intro σ
    have h' := hT σ
    simp only [pointsAlgebraicClosure, Affine.Point.map_some, Affine.Point.some.injEq,
      AlgEquiv.coe_toAlgHom] at h'
    exact h'.1
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed X).2 hfix
  exact ⟨x, by simp [hx]⟩

theorem twoCubicEqAlgebraMap (W : WeierstrassCurve L) (x : L) :
    twoCubic (W.baseChange (AlgebraicClosure L)) (algebraMap L _ x) =
      algebraMap L _ (twoCubic W x) := by
  simp [twoCubic, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, map_ofNat]

end Curves

section Cubic

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

theorem vAddIdentity_42 {p : ℕ} (hp0 : (p : L) ≠ 0) (hw : w.valuation L (6 * p : L) = 1) :
    vAdd w (2 : L) = 0 ∧ vAdd w (3 : L) = 0 ∧ vAdd w (p : L) = 0 := by
  have valuationInProof_87 : vAdd w (6 * p : L) = 0 := by
    unfold vAdd
    rw [hw]
    simp
  have n2Impl := vAddNonneg (L := L) w 2
  have toNNRealSubmodule := vAddNonneg (L := L) w 3
  have valuationIdentity_7 := vAddNonneg (L := L) w p
  simp only [Nat.cast_ofNat] at n2Impl toNNRealSubmodule
  rw [show (6 * p : L) = 2 * 3 * p by ring,
    vAddIdentity_2 w (mul_ne_zero two_ne_zero three_ne_zero) hp0, vAddIdentity_2 w two_ne_zero three_ne_zero]
    at valuationInProof_87
  omega

theorem vAddCondition (h2 : vAdd w (2 : L) = 0) (h3 : vAdd w (3 : L) = 0) {c₄ ξ : L} {b : ℤ}
    (h4 : VAddCondition_4 w (2 * b) c₄) (hξ : VAddCondition_4 w b ξ) :
    VAddCondition_4 w (3 * b) (4 * ξ ^ 3 - c₄ / 12 * ξ) := by
  have u4 := cNeVAdd_2 h2 h3 (c := 4) 2 0 (by norm_num)
  have hYEqPair := xDistinct (cNeVAdd_2 h2 h3 (c := 12) 2 1 (by norm_num))
  rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ = 4 * (ξ * ξ * ξ) - 12⁻¹ * (c₄ * ξ) by ring]
  exact (VAddCondition_4.mulNeZeroMulMem u4 (((hξ.mul hξ).mul hξ).mono (by omega))).intermediateFieldGt
    (VAddCondition_4.mulNeZeroMulMem hYEqPair ((h4.mul hξ).mono (by omega)))

theorem vAddVAddCondition (h2 : vAdd w (2 : L) = 0) (h3 : vAdd w (3 : L) = 0) {c₄ c₆ ξ : L} {b : ℤ}
    (hb : ¬ (3 : ℤ) ∣ b) (h6Impl : c₆ ≠ 0) (hVAddEqB : vAdd w c₆ = b) (h4 : VAddCondition_4 w (2 * b) c₄) :
    4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 ≠ 0 ∧ vAdd w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) ≤ b ∧
      (vAdd w (4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216) = b → VAddCondition_4 w b ξ) := by
  have hXDistinctIdentity := xDistinct (cNeVAdd_2 h2 h3 (c := 216) 3 3 (by norm_num))
  have hc : -216⁻¹ * c₆ ≠ 0 ∧ vAdd w (-216⁻¹ * c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 hXDistinctIdentity.1) h6Impl, by
      rw [vAddIdentity_2 w (neg_ne_zero.2 hXDistinctIdentity.1) h6Impl, vAddIdentity_15, hXDistinctIdentity.2, hVAddEqB, zero_add]⟩
  by_cases hξ : VAddCondition_4 w b ξ
  · have ht := vAddCondition h2 h3 h4 hξ
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = -216⁻¹ * c₆ + (4 * ξ ^ 3 - c₄ / 12 * ξ) by ring]
    obtain ⟨hNeInProof, heq⟩ := addNeVAdd w hc.1 (ht.imp_right fun h => by rw [hc.2]; omega)
    exact ⟨hNeInProof, by rw [heq, hc.2], fun _ => hξ⟩
  · have hValueNeZero_17 : ξ ≠ 0 := fun h => hξ (Or.inl h)
    have ht : ¬ b < 3 * vAdd w ξ := fun h => hξ (Or.inr h)
    have ht' : 3 * vAdd w ξ < b := by
      rcases lt_or_eq_of_le (not_lt.1 ht) with h | h
      · exact h
      · exact absurd ⟨vAdd w ξ, h.symm⟩ hb
    have hAevalIffEval : VAddCondition_4 w (3 * vAdd w ξ - 1) ξ := Or.inr (by omega)
    have u4 := cNeVAdd_2 h2 h3 (c := 4) 2 0 (by norm_num)
    have hYEqPair := xDistinct (cNeVAdd_2 h2 h3 (c := 12) 2 1 (by norm_num))
    have hx : 4 * ξ ^ 3 ≠ 0 ∧ vAdd w (4 * ξ ^ 3) = 3 * vAdd w ξ :=
      ⟨mul_ne_zero u4.1 (pow_ne_zero _ hValueNeZero_17), by
        rw [vAddIdentity_2 w u4.1 (pow_ne_zero _ hValueNeZero_17), u4.2, vAddIdentity_3 w hValueNeZero_17]
        push_cast
        ring⟩
    have hc' : VAddCondition_4 w (9 * vAdd w ξ) (-216⁻¹ * c₆) := Or.inr (by rw [hc.2]; omega)
    have hr : VAddCondition_4 w (9 * vAdd w ξ) (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) :=
      ((VAddCondition_4.mulNeZeroMulMem hYEqPair (h4.mul hAevalIffEval).existsCharZeroIsAlgClosed).mono (by omega)).add hc'
    rw [show 4 * ξ ^ 3 - c₄ / 12 * ξ - c₆ / 216 = 4 * ξ ^ 3 + (12⁻¹ * -(c₄ * ξ) + -216⁻¹ * c₆) by
      ring]
    obtain ⟨hNeInProof, heq⟩ := addNeVAdd w hx.1 (hr.imp_right fun h => by rw [hx.2]; omega)
    exact ⟨hNeInProof, by rw [heq, hx.2]; omega, fun h => by rw [heq, hx.2] at h; omega⟩

theorem vAddDistinct (h2 : vAdd w (2 : L) = 0) (h3 : vAdd w (3 : L) = 0) {W : WeierstrassCurve L}
    (hΔ : W.Δ ≠ 0) (hj : 0 ≤ vAdd w (jInv W)) (lamInProof_82 : ¬ (3 : ℤ) ∣ vAdd w W.Δ) :
    W.c₆ ≠ 0 ∧ vAdd w W.Δ = 2 * vAdd w W.c₆ ∧ VAddCondition_4 w (2 * vAdd w W.c₆) W.c₄ := by
  have hc4Impl : W.c₄ = 0 ∨ (W.c₄ ≠ 0 ∧ vAdd w W.Δ < 3 * vAdd w W.c₄) := by
    by_cases h : W.c₄ = 0
    · exact Or.inl h
    right
    refine ⟨h, ?_⟩
    have hj' := hj
    unfold jInv at hj'
    rw [div_eq_mul_inv, vAddIdentity_2 w (pow_ne_zero _ h) (inv_ne_zero hΔ), vAddIdentity_3 w h,
      vAddIdentity_4 w hΔ] at hj'
    push_cast at hj'
    rcases lt_or_eq_of_le (show vAdd w W.Δ ≤ 3 * vAdd w W.c₄ by omega) with h' | h'
    · exact h'
    · exact absurd ⟨_, h'⟩ lamInProof_82
  have hXRep_10 := cNeVAdd_2 h2 h3 (c := 1728) 6 3 (by norm_num)
  have hx : -1728 * W.Δ ≠ 0 ∧ vAdd w (-1728 * W.Δ) = vAdd w W.Δ :=
    ⟨mul_ne_zero (neg_ne_zero.2 hXRep_10.1) hΔ, by
      rw [vAddIdentity_2 w (neg_ne_zero.2 hXRep_10.1) hΔ, vAddIdentity_15, hXRep_10.2, zero_add]⟩
  have hrel : W.c₆ ^ 2 = -1728 * W.Δ + W.c₄ ^ 3 := by linear_combination W.c_relation
  have hy : W.c₄ ^ 3 = 0 ∨ vAdd w (-1728 * W.Δ) < vAdd w (W.c₄ ^ 3) := by
    rcases hc4Impl with h | ⟨h0, h⟩
    · left
      rw [h]
      ring
    · right
      rw [hx.2, vAddIdentity_3 w h0]
      push_cast
      exact h
  obtain ⟨hNeInProof, heq⟩ := addNeVAdd w hx.1 hy
  rw [← hrel] at hNeInProof heq
  have h6Impl : W.c₆ ≠ 0 := fun h => hNeInProof (by rw [h]; ring)
  rw [vAddIdentity_3 w h6Impl, hx.2] at heq
  push_cast at heq
  refine ⟨h6Impl, by omega, ?_⟩
  rcases hc4Impl with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem cardNeVAdd {s : Finset ℕ} (f : ℕ → L) (hf : ∀ k ∈ s, f k ≠ 0) {Δ : L} (hΔ : Δ ≠ 0) {b : ℤ}
    (hd : vAdd w Δ = 2 * b) :
    (∏ k ∈ s, f k) ^ 2 / Δ ^ s.card ≠ 0 ∧
      vAdd w ((∏ k ∈ s, f k) ^ 2 / Δ ^ s.card) = ∑ k ∈ s, 2 * (vAdd w (f k) - b) := by
  have hP : ∏ k ∈ s, f k ≠ 0 := Finset.prod_ne_zero_iff.2 hf
  refine ⟨div_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hΔ), ?_⟩
  rw [div_eq_mul_inv, vAddIdentity_2 w (pow_ne_zero _ hP) (inv_ne_zero (pow_ne_zero _ hΔ)),
    vAddIdentity_4 w (pow_ne_zero _ hΔ), vAddIdentity_3 w hP, vAddIdentity_3 w hΔ, vAddIdentity_5 w s f hf, hd]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

end Cubic

end ArithmeticVariantsCondition_91

open ArithmeticVariantsCondition_91 in
theorem primeCastNeZero_3 : ArithmeticVariantsCondition_91 := by
  intro hT _ L _ _ W p hΔ hp hPBound hfix w hw hj
  by_contra lamInProof_82
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨h2, h3, hAevalEqPow⟩ := vAddIdentity_42 hp0 hw
  obtain ⟨h6Impl, hd, h4⟩ := vAddDistinct h2 h3 hΔ hj lamInProof_82
  set b := vAdd w W.c₆ with hVAddEqB
  have hb : ¬ (3 : ℤ) ∣ b := by omega
  have hPolynomialIdentity_6 : ∀ x : L, twoCubic W x ≠ 0 ∧ vAdd w (twoCubic W x) ≤ b ∧
      (vAdd w (twoCubic W x) = b → VAddCondition_4 w b (x + W.b₂ / 12)) := fun x => by
    rw [szpiroConjectureSharpEqRoot]
    exact vAddVAddCondition h2 h3 hb h6Impl hVAddEqB.symm h4
  obtain ⟨e, he, hprodImpl⟩ := hT L W p hΔ (by omega)
  have hte : ∀ v, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert e.map_zero
    ext i
    simp
  have hdescInProof : ∀ {T : AlgebraMapCarrier W}, p • T = 0 → ∀ k : ℕ, p • (k • T) = 0 := fun hT k => by
    rw [smul_comm, hT, smul_zero]
  have hdesc : ∀ T : AlgebraMapCarrier W, p • T = 0 →
      ∃ x : L, T.xRep 0 = algebraMap L (AlgebraicClosure L) x :=
    fun T hT => xRepEqAlgebraMap fun σ => hfix T σ hT
  choose! periodPairWeierstrassP_2 hxL using hdesc
  obtain ⟨r, hr⟩ : ∃ r : AlgebraMapCarrier W → L, ∀ T, r T =
      (∏ k ∈ Finset.Ico 1 p, twoCubic W (periodPairWeierstrassP_2 (k • T))) ^ 2 / W.Δ ^ (Finset.Ico 1 p).card :=
    ⟨_, fun _ => rfl⟩
  have infinitePlaceInProof_41 : ∀ T : AlgebraMapCarrier W, p • T = 0 →
      icoTwoCubic (W.baseChange (AlgebraicClosure L)) p T = algebraMap L _ (r T) := by
    intro T hT
    have hValueNeZero_15 : (W.baseChange (AlgebraicClosure L)).Δ = algebraMap L _ W.Δ := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    have hIcoIdentity_6 :
        ∏ k ∈ Finset.Ico 1 p, twoCubic (W.baseChange (AlgebraicClosure L)) ((k • T).xRep 0) =
        algebraMap L _ (∏ k ∈ Finset.Ico 1 p, twoCubic W (periodPairWeierstrassP_2 (k • T))) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun k _ => by rw [hxL _ (hdescInProof hT k), twoCubicEqAlgebraMap]
    rw [icoTwoCubic, hIcoIdentity_6, hValueNeZero_15, hr, Nat.card_Ico, map_div₀, map_pow, map_pow]
  have logHeightLeNum : ∀ T : AlgebraMapCarrier W, r T ≠ 0 ∧
      vAdd w (r T) = ∑ k ∈ Finset.Ico 1 p, 2 * (vAdd w (twoCubic W (periodPairWeierstrassP_2 (k • T))) - b) := by
    intro T
    rw [hr]
    exact cardNeVAdd (fun k => twoCubic W (periodPairWeierstrassP_2 (k • T))) (fun k _ => (hPolynomialIdentity_6 _).1) hΔ hd
  have hL :
      (p : L) ^ (12 * (p - 1)) * ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), r (e v) = 1 := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_one, ← hprodImpl, map_mul, map_pow, map_natCast, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun v _ => (infinitePlaceInProof_41 _ (hte v)).symm
  have hsum := congrArg (vAdd w) hL
  rw [vAddIdentity_2 w (pow_ne_zero _ hp0) (Finset.prod_ne_zero_iff.2 fun v _ => (logHeightLeNum _).1),
    vAddIdentity_3 w hp0, hAevalEqPow, vAddIdentity_5 w _ _ (fun v _ => (logHeightLeNum _).1), vAddEqZero_5,
    Finset.sum_congr rfl fun v _ => (logHeightLeNum (e v)).2] at hsum
  simp only [mul_zero, zero_add] at hsum
  have hnp : ∀ T : AlgebraMapCarrier W, ∀ k ∈ Finset.Ico 1 p,
      2 * (vAdd w (twoCubic W (periodPairWeierstrassP_2 (k • T))) - b) ≤ 0 := fun T k _ => by
    have := (hPolynomialIdentity_6 (periodPairWeierstrassP_2 (k • T))).2.1
    omega
  have hzeroImpl := (Finset.sum_eq_zero_iff_of_nonpos fun v _ => Finset.sum_nonpos (hnp (e v))).1 hsum
  have hbig : ∀ T : AlgebraMapCarrier W, p • T = 0 → T ≠ 0 → VAddCondition_4 w b (periodPairWeierstrassP_2 T + W.b₂ / 12) := by
    intro T hT hT0Impl
    obtain ⟨v, rfl⟩ := he.2 T hT
    have hvImpl : v ∈ Finset.univ.erase 0 :=
      Finset.mem_erase.2 ⟨fun h => hT0Impl (by rw [h, map_zero]), Finset.mem_univ _⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonpos (hnp (e v))).1 (hzeroImpl v hvImpl) 1
      (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    rw [one_smul] at h1
    exact (hPolynomialIdentity_6 _).2.2 (by omega)
  have hv₀ : (fun _ => 1 : Fin 2 → ZMod p) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨P, hPe⟩ : ∃ P, P = e (fun _ => 1) := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := fun h => hv₀ (he.1 (hPe ▸ h.trans e.map_zero.symm))
  have hEvalGtElim : p • P = 0 := hPe ▸ hte _
  have hordImpl : addOrderOf P = p := addOrderOf_eq_prime hEvalGtElim hP0
  have hk : ∀ k : ℕ, k • P = 0 → p ∣ k := fun k hk => hordImpl ▸ addOrderOf_dvd_of_nsmul_eq_zero hk
  have hValueNeZero_24 : 2 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 2 h)
    omega
  have hAffinePoint : 3 • P ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by norm_num) (hk 3 h)
    omega
  have hX : P.xRep 0 ≠ (2 • P).xRep 0 := by
    intro h
    rcases pIdentity_13 hP0 hValueNeZero_24 h with h' | h'
    · exact hP0 (left_eq_add.1 (h'.trans (two_nsmul P)))
    · apply hAffinePoint
      rw [show 3 • P = P + 2 • P by abel]
      nth_rewrite 1 [h']
      exact neg_add_cancel _
  have hidImpl := xRepEqTwoCubic (W.baseChange (AlgebraicClosure L)) hP0 hValueNeZero_24 hX
  have hb₂ : (W.baseChange (AlgebraicClosure L)).b₂ = algebraMap L _ W.b₂ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  rw [show P + 2 • P = 3 • P by abel, show P - 2 • P = -P by abel, Affine.Point.xRep_neg,
    hxL P hEvalGtElim, hxL _ (hdescInProof hEvalGtElim 2), hxL _ (hdescInProof hEvalGtElim 3), twoCubicEqAlgebraMap, twoCubicEqAlgebraMap,
    hb₂] at hidImpl
  have hPadicNorm_2 : 2 * (periodPairWeierstrassP_2 P - periodPairWeierstrassP_2 (2 • P)) ^ 2 *
      (periodPairWeierstrassP_2 (3 • P) + periodPairWeierstrassP_2 P + 2 * periodPairWeierstrassP_2 P + 2 * periodPairWeierstrassP_2 (2 • P) + W.b₂ / 2) =
        twoCubic W (periodPairWeierstrassP_2 P) + twoCubic W (periodPairWeierstrassP_2 (2 • P)) := by
    apply (algebraMap L (AlgebraicClosure L)).injective
    simpa [map_ofNat] using hidImpl
  have b1Impl := hbig P hEvalGtElim hP0
  have b2Impl := hbig _ (hdescInProof hEvalGtElim 2) hValueNeZero_24
  have b3Impl := hbig _ (hdescInProof hEvalGtElim 3) hAffinePoint
  have primrecGtUnpair := cNeVAdd_2 h2 h3 (c := 2) 1 0 (by norm_num)
  have wittVector := cNeVAdd_2 h2 h3 (c := 3) 0 1 (by norm_num)
  have hXDistinctIdentity_2 := xDistinct (cNeVAdd_2 h2 h3 (c := 108) 2 3 (by norm_num))
  have hleft := VAddCondition_4.mulNeZeroMulMem primrecGtUnpair ((((b1Impl.intermediateFieldGt b2Impl).mul (b1Impl.intermediateFieldGt b2Impl)).mul
    ((b3Impl.add (VAddCondition_4.mulNeZeroMulMem wittVector b1Impl)).add (VAddCondition_4.mulNeZeroMulMem primrecGtUnpair b2Impl))).mono
      (show 3 * b ≤ b + b + b by omega))
  have hc : -108⁻¹ * W.c₆ ≠ 0 ∧ vAdd w (-108⁻¹ * W.c₆) = b :=
    ⟨mul_ne_zero (neg_ne_zero.2 hXDistinctIdentity_2.1) h6Impl, by
      rw [vAddIdentity_2 w (neg_ne_zero.2 hXDistinctIdentity_2.1) h6Impl, vAddIdentity_15, hXDistinctIdentity_2.2, zero_add]⟩
  have hRelBoundIdentity_2 := (vAddCondition h2 h3 h4 b1Impl).add (vAddCondition h2 h3 h4 b2Impl)
  obtain ⟨hNeInProof, heq⟩ := addNeVAdd w hc.1 (hRelBoundIdentity_2.imp_right fun h => by rw [hc.2]; omega)
  rw [show 2 * ((periodPairWeierstrassP_2 P + W.b₂ / 12 - (periodPairWeierstrassP_2 (2 • P) + W.b₂ / 12)) *
      (periodPairWeierstrassP_2 P + W.b₂ / 12 - (periodPairWeierstrassP_2 (2 • P) + W.b₂ / 12)) *
      (periodPairWeierstrassP_2 (3 • P) + W.b₂ / 12 + 3 * (periodPairWeierstrassP_2 P + W.b₂ / 12) + 2 * (periodPairWeierstrassP_2 (2 • P) + W.b₂ / 12))) =
      -108⁻¹ * W.c₆ + ((4 * (periodPairWeierstrassP_2 P + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (periodPairWeierstrassP_2 P + W.b₂ / 12)) +
        (4 * (periodPairWeierstrassP_2 (2 • P) + W.b₂ / 12) ^ 3 - W.c₄ / 12 * (periodPairWeierstrassP_2 (2 • P) + W.b₂ / 12))) by
    rw [szpiroConjectureSharpEqRoot, szpiroConjectureSharpEqRoot] at hPadicNorm_2
    linear_combination hPadicNorm_2] at hleft
  rcases hleft with h | h
  · exact hNeInProof h
  · rw [heq, hc.2] at h
    omega

end Arithmetic.Variants.ModularFormHeights
