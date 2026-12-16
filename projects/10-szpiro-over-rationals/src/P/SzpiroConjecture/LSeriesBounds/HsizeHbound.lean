module
public import P.SzpiroConjecture.LSeriesBounds.CorollariesCondition

namespace Corollaries

open WeierstrassCurve Filter Topology Real

section Substitution

variable (W : WeierstrassCurve ℚ) (v : ℚ)

private def weierstrassCurve_12 : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, -27 * W.c₄ / v ^ 4, -54 * W.c₆ / v ^ 6⟩

private def corollariesInProof_246 (x : ℚ) : ℚ := (36 * x + 3 * W.b₂) / v ^ 2

private def corollariesInProof_326 (x y : ℚ) : ℚ := 108 * (2 * y + W.a₁ * x + W.a₃) / v ^ 3

variable {W v}

private lemma iffMulEqZeroOrIffRight {c a b : ℚ} (hc : c ≠ 0) (h : a = c * b) : a = 0 ↔ b = 0 := by
  rw [h, mul_eq_zero, or_iff_right hc]

private lemma weierstrassCurveIffToAffine_3 (hvImpl : v ≠ 0) (x y : ℚ) :
    (weierstrassCurve_12 W v).toAffine.Equation (corollariesInProof_246 W v x) (corollariesInProof_326 W v x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.equation_iff', Affine.equation_iff']
  refine iffMulEqZeroOrIffRight (c := 46656 / v ^ 6) (by positivity) ?_
  simp only [weierstrassCurve_12, corollariesInProof_246, corollariesInProof_326, c₄, c₆, b₂, b₄, b₆]
  field_simp
  ring

private lemma weierstrassCurveIffToAffine (hvImpl : v ≠ 0) (x y : ℚ) :
    (weierstrassCurve_12 W v).toAffine.Nonsingular (corollariesInProof_246 W v x) (corollariesInProof_326 W v x y) ↔
      W.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff', Affine.nonsingular_iff', weierstrassCurveIffToAffine_3 hvImpl]
  refine and_congr_right fun _ => ?_
  have hX : (weierstrassCurve_12 W v).a₁ * corollariesInProof_326 W v x y -
      (3 * corollariesInProof_246 W v x ^ 2 + 2 * (weierstrassCurve_12 W v).a₂ * corollariesInProof_246 W v x +
        (weierstrassCurve_12 W v).a₄) =
      648 / v ^ 4 * (2 * (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) -
        W.a₁ * (2 * y + W.a₁ * x + W.a₃)) := by
    simp only [weierstrassCurve_12, corollariesInProof_246, corollariesInProof_326, c₄, b₂, b₄]
    field_simp
    ring
  have hY : 2 * corollariesInProof_326 W v x y + (weierstrassCurve_12 W v).a₁ * corollariesInProof_246 W v x +
      (weierstrassCurve_12 W v).a₃ = 216 / v ^ 3 * (2 * y + W.a₁ * x + W.a₃) := by
    simp only [weierstrassCurve_12, corollariesInProof_326]
    field_simp
    ring
  have h4 : (648 : ℚ) / v ^ 4 ≠ 0 := by positivity
  have h3 : (216 : ℚ) / v ^ 3 ≠ 0 := by positivity
  rw [hX, hY, ← not_iff_not, not_or, not_or, not_not, not_not, not_not, not_not,
    mul_eq_zero, mul_eq_zero, or_iff_right h4, or_iff_right h3]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1 / 2 + W.a₁ * h2 / 2, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination 2 * h1 - W.a₁ * h2, h2⟩

private lemma subEqPow_5 (hvImpl : v ≠ 0) (x₁ x₂ : ℚ) :
    corollariesInProof_246 W v x₁ - corollariesInProof_246 W v x₂ = 36 / v ^ 2 * (x₁ - x₂) := by
  simp only [corollariesInProof_246]
  field_simp
  ring

private lemma iffSubEqZeroMulEqZero (hvImpl : v ≠ 0) {x₁ x₂ : ℚ} :
    corollariesInProof_246 W v x₁ = corollariesInProof_246 W v x₂ ↔ x₁ = x₂ := by
  rw [← sub_eq_zero, subEqPow_5 hvImpl, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]

private lemma weierstrassCurveEqToAffine_2 (hvImpl : v ≠ 0) (x y₁ y₂ : ℚ) :
    corollariesInProof_326 W v x y₁ -
        (weierstrassCurve_12 W v).toAffine.negY (corollariesInProof_246 W v x) (corollariesInProof_326 W v x y₂) =
      216 / v ^ 3 * (y₁ - W.toAffine.negY x y₂) := by
  simp only [Affine.negY, weierstrassCurve_12, corollariesInProof_326]
  field_simp
  ring

private lemma weierstrassCurveIffToAffine_2 (hvImpl : v ≠ 0) {x₁ x₂ y₁ y₂ : ℚ} :
    (corollariesInProof_246 W v x₁ = corollariesInProof_246 W v x₂ ∧ corollariesInProof_326 W v x₁ y₁ =
        (weierstrassCurve_12 W v).toAffine.negY (corollariesInProof_246 W v x₂) (corollariesInProof_326 W v x₂ y₂)) ↔
      (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
  rw [iffSubEqZeroMulEqZero hvImpl]
  refine ⟨fun ⟨hx, hy⟩ => ⟨hx, ?_⟩, fun ⟨hx, hy⟩ => ⟨hx, ?_⟩⟩ <;> subst hx
  · rwa [← sub_eq_zero, weierstrassCurveEqToAffine_2 hvImpl, mul_eq_zero, or_iff_right (by positivity),
      sub_eq_zero] at hy
  · rw [← sub_eq_zero, weierstrassCurveEqToAffine_2 hvImpl, hy, sub_self, mul_zero]

private lemma weierstrassCurveEqToAffine_4 (hvImpl : v ≠ 0) {x₁ x₂ y₁ y₂ : ℚ} (h₁ : W.toAffine.Equation x₁ y₁)
    (h₂ : W.toAffine.Equation x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (weierstrassCurve_12 W v).toAffine.slope (corollariesInProof_246 W v x₁) (corollariesInProof_246 W v x₂)
        (corollariesInProof_326 W v x₁ y₁) (corollariesInProof_326 W v x₂ y₂) =
      3 * (2 * W.toAffine.slope x₁ x₂ y₁ y₂ + W.a₁) / v := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hy' : corollariesInProof_326 W v x₁ y₁ ≠
        (weierstrassCurve_12 W v).toAffine.negY (corollariesInProof_246 W v x₂) (corollariesInProof_326 W v x₂ y₂) :=
      fun h => hxy ((weierstrassCurveIffToAffine_2 hvImpl).1 ⟨(iffSubEqZeroMulEqZero hvImpl).2 hx, h⟩)
    have hyyImpl : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx hyyImpl
    have hD : 2 * y₁ + W.a₁ * x₁ + W.a₃ ≠ 0 := by
      intro h
      apply hy
      simp only [Affine.negY]
      linear_combination h
    rw [Affine.slope_of_Y_ne rfl hy, Affine.slope_of_Y_ne rfl hy']
    have e1 : y₁ - W.toAffine.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
      simp only [Affine.negY]
      ring
    have e2 : corollariesInProof_326 W v x₁ y₁ -
        (weierstrassCurve_12 W v).toAffine.negY (corollariesInProof_246 W v x₁) (corollariesInProof_326 W v x₁ y₁) =
        216 / v ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) := by
      rw [weierstrassCurveEqToAffine_2 hvImpl, e1]
    rw [e1, e2]
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) /
        (2 * y₁ + W.a₁ * x₁ + W.a₃) = ℓ := ⟨_, rfl⟩
    have hDecIdentity := (div_eq_iff hD).1 hℓ
    have hden : 216 / v ^ 3 * (2 * y₁ + W.a₁ * x₁ + W.a₃) ≠ 0 := mul_ne_zero (by positivity) hD
    rw [hℓ, div_eq_iff hden]
    simp only [weierstrassCurve_12, corollariesInProof_246, c₄, b₂, b₄]
    linear_combination (1296 / v ^ 4) * hDecIdentity
  · have hx' : corollariesInProof_246 W v x₁ ≠ corollariesInProof_246 W v x₂ :=
      fun h => hx ((iffSubEqZeroMulEqZero hvImpl).1 h)
    rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx']
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    rw [subEqPow_5 hvImpl]
    simp only [corollariesInProof_326]
    field_simp
    ring

private lemma weierstrassCurveEqToAffine (hvImpl : v ≠ 0) (x₁ x₂ ℓ : ℚ) :
    (weierstrassCurve_12 W v).toAffine.addX (corollariesInProof_246 W v x₁) (corollariesInProof_246 W v x₂)
        (3 * (2 * ℓ + W.a₁) / v) = corollariesInProof_246 W v (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, weierstrassCurve_12, corollariesInProof_246, b₂]
  field_simp
  ring

private lemma weierstrassCurveEqToAffine_3 (hvImpl : v ≠ 0) (x₁ x₂ y₁ ℓ : ℚ) :
    (weierstrassCurve_12 W v).toAffine.addY (corollariesInProof_246 W v x₁) (corollariesInProof_246 W v x₂)
        (corollariesInProof_326 W v x₁ y₁) (3 * (2 * ℓ + W.a₁) / v) =
      corollariesInProof_326 W v (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, weierstrassCurve_12,
    corollariesInProof_246, corollariesInProof_326, b₂]
  field_simp
  ring

private noncomputable def toAffinePoint_33 (hvImpl : v ≠ 0) :
    W.toAffine.Point → (weierstrassCurve_12 W v).toAffine.Point
  | .zero => .zero
  | .some x y h =>
    .some (corollariesInProof_246 W v x) (corollariesInProof_326 W v x y) ((weierstrassCurveIffToAffine hvImpl x y).2 h)

private noncomputable def toAffinePoint_36 (hvImpl : v ≠ 0) :
    W.toAffine.Point →+ (weierstrassCurve_12 W v).toAffine.Point where
  toFun := toAffinePoint_33 hvImpl
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
    · have h' := (weierstrassCurveIffToAffine_2 hvImpl).2 hxy
      rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      exact (Affine.Point.add_of_Y_eq h'.1 h'.2).symm
    · have h' := fun h => hxy ((weierstrassCurveIffToAffine_2 (v := v) hvImpl).1 h)
      rw [Affine.Point.add_some hxy]
      simp only [toAffinePoint_33]
      rw [Affine.Point.add_some h', Affine.Point.some.injEq, weierstrassCurveEqToAffine_4 hvImpl h₁.1 h₂.1 hxy,
        weierstrassCurveEqToAffine hvImpl, weierstrassCurveEqToAffine_3 hvImpl]
      exact ⟨rfl, rfl⟩

private lemma corollariesIdentity_3 (hvImpl : v ≠ 0) {x y : ℚ} (h : W.toAffine.Nonsingular x y) :
    toAffinePoint_36 hvImpl (.some x y h) =
      .some (corollariesInProof_246 W v x) (corollariesInProof_326 W v x y) ((weierstrassCurveIffToAffine hvImpl x y).2 h) :=
  rfl

private lemma bijectiveInProof_10 (hvImpl : v ≠ 0) : Function.Bijective (toAffinePoint_36 (W := W) hvImpl) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
    · rfl
    · exact absurd h (by rw [corollariesIdentity_3]; exact fun h => nomatch h)
    · exact absurd h (by rw [corollariesIdentity_3]; exact fun h => nomatch h)
    · rw [corollariesIdentity_3, corollariesIdentity_3, Affine.Point.some.injEq] at h
      obtain ⟨hx, hy⟩ := h
      obtain rfl := (iffSubEqZeroMulEqZero hvImpl).1 hx
      have hy' : y₁ = y₂ := by
        simp only [corollariesInProof_326] at hy
        field_simp at hy
        linarith
      subst hy'
      rfl
  · rintro (_ | ⟨x', y', h'⟩)
    · exact ⟨.zero, rfl⟩
    · obtain ⟨x, rfl⟩ : ∃ x, corollariesInProof_246 W v x = x' :=
        ⟨(v ^ 2 * x' - 3 * W.b₂) / 36, by simp only [corollariesInProof_246]; field_simp; ring⟩
      obtain ⟨y, rfl⟩ : ∃ y, corollariesInProof_326 W v x y = y' :=
        ⟨(v ^ 3 * y' / 108 - W.a₁ * x - W.a₃) / 2, by simp only [corollariesInProof_326]; field_simp; ring⟩
      exact ⟨.some x y ((weierstrassCurveIffToAffine hvImpl x y).1 h'), rfl⟩

end Substitution

section HyperbolicUniformPointsCondition

open Height

private lemma logHeightBound_25 (a b x : ℚ) :
    logHeight₁ (a * x + b) ≤
      logHeight₁ x + (totalWeight ℚ * Real.log 2 + logHeight₁ a + logHeight₁ b) := by
  have h1 := logHeight₁_add_le (a * x) b
  have h2 := logHeight₁_mul_le a x
  linarith

variable {W : WeierstrassCurve ℚ} {v : ℚ}

private lemma toAffineLeK (hvImpl : v ≠ 0) :
    ∃ K : ℝ, ∀ P : W.toAffine.Point, |(toAffinePoint_36 hvImpl P).naiveHeight - P.naiveHeight| ≤ K := by
  set K₁ := totalWeight ℚ * Real.log 2 + logHeight₁ (36 / v ^ 2) + logHeight₁ (3 * W.b₂ / v ^ 2)
  set K₂ := totalWeight ℚ * Real.log 2 + logHeight₁ (v ^ 2 / 36) + logHeight₁ (-W.b₂ / 12)
  have hK₂ : 0 ≤ K₂ := by
    have := zero_le_logHeight₁ (v ^ 2 / 36)
    have := zero_le_logHeight₁ (-W.b₂ / 12)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (totalWeight ℚ)) (Real.log_pos
      (by norm_num : (1 : ℝ) < 2)).le
    linarith
  refine ⟨max K₁ K₂, ?_⟩
  rintro (_ | ⟨x, y, h⟩)
  · change |(0 : (weierstrassCurve_12 W v).toAffine.Point).naiveHeight -
      (0 : W.toAffine.Point).naiveHeight| ≤ _
    rw [Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    simpa using le_max_of_le_right hK₂
  · rw [corollariesIdentity_3, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.naiveHeight_eq_logHeight₁, Affine.Point.xRep_some, Affine.Point.xRep_some]
    simp only [Matrix.cons_val_zero]
    have e1 : corollariesInProof_246 W v x = 36 / v ^ 2 * x + 3 * W.b₂ / v ^ 2 := by
      simp only [corollariesInProof_246]
      ring
    have e2 : x = v ^ 2 / 36 * corollariesInProof_246 W v x + -W.b₂ / 12 := by
      simp only [corollariesInProof_246]
      field_simp
      ring
    have h1 := logHeightBound_25 (36 / v ^ 2) (3 * W.b₂ / v ^ 2) x
    have h2 := logHeightBound_25 (v ^ 2 / 36) (-W.b₂ / 12) (corollariesInProof_246 W v x)
    rw [← e1] at h1
    rw [← e2] at h2
    rw [abs_sub_le_iff]
    constructor
    · linarith [le_max_left K₁ K₂]
    · linarith [le_max_right K₁ K₂]

private lemma naiveHeightLeK (hvImpl : v ≠ 0) (W' : WeierstrassCurve ℚ)
    (hW' : W' = weierstrassCurve_12 W v) :
    ∃ (e : W.toAffine.Point ≃+ W'.toAffine.Point) (K : ℝ),
      ∀ P, |(e P).naiveHeight - P.naiveHeight| ≤ K := by
  subst hW'
  obtain ⟨K, hK⟩ := toAffineLeK (W := W) hvImpl
  exact ⟨AddEquiv.ofBijective (toAffinePoint_36 hvImpl) (bijectiveInProof_10 hvImpl), K, hK⟩

end HyperbolicUniformPointsCondition

private lemma tendstoGtAtTop_75 {f g : ℕ → ℝ} {K L : ℝ} (hK : ∀ m, |g m - f m| ≤ K)
    (hg : Tendsto (fun m => g m / 4 ^ m) atTop (𝓝 L)) :
    Tendsto (fun m => f m / 4 ^ m) atTop (𝓝 L) := by
  have h0 : Tendsto (fun m : ℕ => K / (4 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hd : Tendsto (fun m => (g m - f m) / 4 ^ m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) h0
    have hAddEqMulLeMulRight : (0 : ℝ) < 4 ^ m := pow_pos (by norm_num) m
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hAddEqMulLeMulRight]
    exact div_le_div_of_nonneg_right (hK m) hAddEqMulLeMulRight.le
  have := hg.sub hd
  simp only [sub_zero] at this
  refine this.congr fun m => ?_
  ring

private lemma wBound_4 (hminImpl : WeierstrassCurveIsGloballyMinimal_2) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hW : IsGloballyMinimal W) (w : ℕ) (hw : 0 < w) (h4 : (w : ℤ) ^ 4 ∣ 27 * W.c₄)
    (h6Impl : (w : ℤ) ^ 6 ∣ 54 * W.c₆) : w ≤ 36 := by
  obtain ⟨d, hd⟩ := Nat.gcd_dvd_left w 6
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right w 6
  have hg : 0 < Nat.gcd w 6 := Nat.gcd_pos_of_pos_right w (by norm_num : 0 < 6)
  have hcop : Nat.Coprime d k := by
    have := Nat.coprime_div_gcd_div_gcd (m := w) (n := 6) hg
    have e1 : w / Nat.gcd w 6 = d :=
      Nat.div_eq_of_eq_mul_left hg (by rw [mul_comm]; exact hd)
    have e2 : 6 / Nat.gcd w 6 = k :=
      Nat.div_eq_of_eq_mul_left hg (by rw [mul_comm]; exact hk)
    rwa [e1, e2] at this
  have hd0Impl : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h, mul_zero] at hd
      omega
    · exact h
  have hgzImpl : ((Nat.gcd w 6 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hwz : (w : ℤ) = (Nat.gcd w 6 : ℤ) * d := by exact_mod_cast hd
  have hGcdIdentity : (6 : ℤ) = (Nat.gcd w 6 : ℤ) * k := by exact_mod_cast hk
  have hcz : IsCoprime (d : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have distInProof_14 : (d : ℤ) ^ 4 ∣ W.c₄ := by
    have : (w : ℤ) ^ 4 ∣ 6 ^ 4 * W.c₄ := h4.trans ⟨48, by ring⟩
    rw [hwz, hGcdIdentity, mul_pow, mul_pow, mul_assoc] at this
    exact (hcz.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left
      ((mul_dvd_mul_iff_left (pow_ne_zero 4 hgzImpl)).1 this)
  have hPowEqPowBound_3 : (d : ℤ) ^ 6 ∣ W.c₆ := by
    have : (w : ℤ) ^ 6 ∣ 6 ^ 6 * W.c₆ := h6Impl.trans ⟨864, by ring⟩
    rw [hwz, hGcdIdentity, mul_pow, mul_pow, mul_assoc] at this
    exact (hcz.pow (m := 6) (n := 6)).dvd_of_dvd_mul_left
      ((mul_dvd_mul_iff_left (pow_ne_zero 6 hgzImpl)).1 this)
  have hNaiveHeight : d ≤ 6 := hminImpl W hΔ hW d hd0Impl distInProof_14 hPowEqPowBound_3
  have hGcdEqLeOfDvd : Nat.gcd w 6 ≤ 6 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right w 6)
  rw [hd]
  calc Nat.gcd w 6 * d ≤ 6 * 6 := Nat.mul_le_mul hGcdEqLeOfDvd hNaiveHeight
    _ = 36 := by norm_num

private lemma xLeLog_5 : ∃ c : ℝ, 0 < c ∧ ∀ X M : ℝ, 1 ≤ X → X ≤ 36 ^ 12 * M →
    c * Real.log X ≤ Real.log (max M 2) := by
  obtain ⟨N, hXIdentity_2⟩ : ∃ N : ℝ, N = 36 ^ 12 := ⟨_, rfl⟩
  have hN : 2 ≤ N := by rw [hXIdentity_2]; norm_num
  have hLogBound_38 : 0 < Real.log N := Real.log_pos (by linarith)
  have hLogIdentity_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have coreInProof_93 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  refine ⟨Real.log 2 / (2 * Real.log N), by positivity, fun X M hX hXLePow => ?_⟩
  rw [← hXIdentity_2] at hXLePow
  have hc : Real.log 2 / (2 * Real.log N) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 / 2 * (2 * Real.log N) = Real.log N := by ring
    linarith
  have hLogEqLogLeLog : 0 ≤ Real.log X := Real.log_nonneg hX
  have memAppendLeft : Real.log 2 ≤ Real.log (max M 2) := Real.log_le_log (by norm_num) (le_max_right _ _)
  rcases le_or_gt X (N ^ 2) with finsuppSingle_53 | expInProof_151
  · have : Real.log X ≤ 2 * Real.log N := by
      calc Real.log X ≤ Real.log (N ^ 2) := Real.log_le_log (by linarith) finsuppSingle_53
        _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
    calc Real.log 2 / (2 * Real.log N) * Real.log X
        ≤ Real.log 2 / (2 * Real.log N) * (2 * Real.log N) := by gcongr
      _ = Real.log 2 := by field_simp
      _ ≤ _ := memAppendLeft
  · have hNpos : 0 < N := by linarith
    have hM : X / N ≤ M := by   rw [div_le_iff₀ hNpos]; linarith
    have hXN : 0 < X / N := by positivity
    have h1 : Real.log X - Real.log N ≤ Real.log (max M 2) := by
      rw [← Real.log_div (by linarith) hNpos.ne']
      exact Real.log_le_log hXN (hM.trans (le_max_left _ _))
    have h2 : 2 * Real.log N <  Real.log X := by
      calc 2 * Real.log N = Real.log (N ^ 2) := by rw [Real.log_pow]; push_cast; ring
        _ < Real.log X := Real.log_lt_log (by positivity) expInProof_151
    calc Real.log 2 / (2 * Real.log N) * Real.log X ≤ 1 / 2 * Real.log X := by gcongr
      _ ≤ _ := by linarith

public theorem hsizeHbound : CorollariesCondition_121 := by
  intro hminImpl hInlIdentityIdentity_2
  obtain ⟨c, hc, hsize⟩ := xLeLog_5
  refine ⟨c, hc, fun W hΔ hW => ?_⟩
  have hbound := wBound_4 hminImpl W hΔ hW
  have hP1 : ((1 : ℕ) : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ ((1 : ℕ) : ℤ) ^ 6 ∣ 54 * W.c₆ := by simp
  obtain ⟨hPowIdentity_10, hUBound_2⟩ := Nat.findGreatest_spec
    (P := fun u : ℕ => (u : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ (u : ℤ) ^ 6 ∣ 54 * W.c₆) (m := 1) (n := 36)
    (by norm_num) hP1
  set u := Nat.findGreatest
    (fun u : ℕ => (u : ℤ) ^ 4 ∣ 27 * W.c₄ ∧ (u : ℤ) ^ 6 ∣ 54 * W.c₆) 36 with starProjectionInProof
  have hu1 : 1 ≤ u := Nat.le_findGreatest (by norm_num) hP1
  have hIsUnitIdentity_5 : u ≤ 36 := Nat.findGreatest_le 36
  obtain ⟨a, ha⟩ := hPowIdentity_10
  obtain ⟨b, hb⟩ := hUBound_2
  have hvImpl : (u : ℚ) ≠ 0 := by
    have : (0 : ℚ) < u := by exact_mod_cast hu1
    exact this.ne'
  have haq : (27 : ℚ) * W.c₄ = (u : ℚ) ^ 4 * a := by exact_mod_cast ha
  have hbq : (54 : ℚ) * W.c₆ = (u : ℚ) ^ 6 * b := by exact_mod_cast hb
  have hPolynomialMembership : shortWeierstrass (-a) (-b) = weierstrassCurve_12 (W.baseChange ℚ) u := by
    ext
    · rfl
    · rfl
    · rfl
    · simp only [shortWeierstrass, weierstrassCurve_12, WeierstrassCurve.baseChange, map_c₄,
        algebraMap_int_eq, eq_intCast]
      push_cast
      rw [eq_div_iff (by positivity)]
      linear_combination haq
    · simp only [shortWeierstrass, weierstrassCurve_12, WeierstrassCurve.baseChange, map_c₆,
        algebraMap_int_eq, eq_intCast]
      push_cast
      rw [eq_div_iff (by positivity)]
      linear_combination hbq
  have hdisc : negCubicDiscr (-a) (-b) ≠ 0 := by
    intro h
    apply hΔ
    have hrel := W.c_relation
    have e1 : ((u : ℤ) ^ 4 * a) ^ 3 = (27 * W.c₄) ^ 3 := by rw [ha]
    have e2 : ((u : ℤ) ^ 6 * b) ^ 2 = (54 * W.c₆) ^ 2 := by rw [hb]
    have key : negCubicDiscr (-a) (-b) * (u : ℤ) ^ 12 = -78732 * (1728 * W.Δ) := by
      simp only [negCubicDiscr]
      linear_combination -4 * e1 + 27 * e2 + 78732 * hrel
    rw [h, zero_mul] at key
    linarith
  have hred : IsScalingMinimal (-a) (-b) := by
    intro p hp ⟨hPowEqZeroLe, hMulDivisibility⟩
    have hPowEqBy_153 : ((u * p : ℕ) : ℤ) ^ 4 ∣ 27 * W.c₄ := by
      rw [ha]
      push_cast
      rw [mul_pow]
      exact mul_dvd_mul_left _ (dvd_neg.1 hPowEqZeroLe)
    have hZmultiples : ((u * p : ℕ) : ℤ) ^ 6 ∣ 54 * W.c₆ := by
      rw [hb]
      push_cast
      rw [mul_pow]
      exact mul_dvd_mul_left _ (dvd_neg.1 hMulDivisibility)
    have hupImpl : u * p ≤ u :=
      Nat.le_findGreatest (hbound _ (Nat.mul_pos hu1 hp.pos) hPowEqBy_153 hZmultiples) ⟨hPowEqBy_153, hZmultiples⟩
    have hp1 : p ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hupImpl) hu1
    have := hp.two_le
    omega
  have heightLeFinrank : c * log (maxInProof_4 (W.map (Int.castRingHom ℂ))) ≤ logCurveHeight (-a) (-b) := by
    have hX : maxInProof_4 (W.map (Int.castRingHom ℂ)) =
        max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
      simp only [maxInProof_4, map_c₄, map_c₆, eq_intCast, Complex.norm_intCast]
    rw [hX, logCurveHeight]
    apply hsize
    · by_cases h4 : W.c₄ = 0
      · have h6Impl : W.c₆ ≠ 0 := by
          intro h6Impl
          apply hΔ
          have := W.c_relation
          rw [h4, h6Impl] at this
          linarith
        have : (1 : ℝ) ≤ |(W.c₆ : ℝ)| := by exact_mod_cast Int.one_le_abs h6Impl
        exact le_max_of_le_right (one_le_pow₀ this)
      · have : (1 : ℝ) ≤ |(W.c₄ : ℝ)| := by exact_mod_cast Int.one_le_abs h4
        exact le_max_of_le_left (one_le_pow₀ this)
    · have hu' : (u : ℝ) ≤ 36 := by exact_mod_cast hIsUnitIdentity_5
      have hValueEqZero_27 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
      have completionEqZero : (27 : ℝ) * W.c₄ = (u : ℝ) ^ 4 * a := by exact_mod_cast ha
      have hbrImpl : (54 : ℝ) * W.c₆ = (u : ℝ) ^ 6 * b := by exact_mod_cast hb
      have singleIdentity := congrArg abs completionEqZero
      have evalIdentity := congrArg abs hbrImpl
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 4)] at singleIdentity
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 54),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 6)] at evalIdentity
      have i4Impl : |(W.c₄ : ℝ)| ≤ 36 ^ 4 * |(a : ℝ)| := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hValueEqZero_27 hu' 4) (abs_nonneg (a : ℝ))
        linarith [abs_nonneg (W.c₄ : ℝ)]
      have powDivisibility : |(W.c₆ : ℝ)| ≤ 36 ^ 6 * |(b : ℝ)| := by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hValueEqZero_27 hu' 6) (abs_nonneg (b : ℝ))
        linarith [abs_nonneg (W.c₆ : ℝ)]
      have hPowerSeriesGt : |(W.c₄ : ℝ)| ^ 3 ≤ 36 ^ 12 * |(a : ℝ)| ^ 3 := by
        calc |(W.c₄ : ℝ)| ^ 3 ≤ (36 ^ 4 * |(a : ℝ)|) ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) i4Impl 3
          _ = 36 ^ 12 * |(a : ℝ)| ^ 3 := by ring
      have hMulLeMulOfNonnegLeftIdentity_7 : |(W.c₆ : ℝ)| ^ 2 ≤ 36 ^ 12 * (b : ℝ) ^ 2 := by
        calc |(W.c₆ : ℝ)| ^ 2 ≤ (36 ^ 6 * |(b : ℝ)|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) powDivisibility 2
          _ = 36 ^ 12 * (b : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; ring
      push_cast
      rw [abs_neg, neg_sq]
      refine max_le (hPowerSeriesGt.trans ?_) (hMulLeMulOfNonnegLeftIdentity_7.trans ?_)
      · gcongr
        exact le_max_left _ _
      · gcongr
        exact le_max_right _ _
  obtain ⟨e, K, hK⟩ := naiveHeightLeK (W := W.baseChange ℚ) hvImpl (shortWeierstrass (-a) (-b)) hPolynomialMembership
  refine ⟨-a, -b, e, hdisc, hred, heightLeFinrank, fun P => ?_⟩
  unfold limUnderAtTop_3
  refine Tendsto.limUnder_eq (tendstoGtAtTop_75 (f := fun m => ((2 ^ m) • P).naiveHeight)
    (g := fun m => ((2 ^ m) • e P).naiveHeight) (K := K) (fun m => ?_)
    (hInlIdentityIdentity_2 (-a) (-b) hdisc (e P)))
  rw [← map_nsmul]
  exact hK _

end Corollaries
