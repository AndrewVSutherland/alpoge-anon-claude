module

public import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition4

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve
open scoped NNReal

section Algebra

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] (W : WeierstrassCurve L)

private noncomputable def toAffinePoint_28 (R : W.toAffine.Point) : L :=
  12 * R.xRep 0 + W.b₂ * R.xRep 1

private noncomputable def xRepInProof_2 (R : W.toAffine.Point) : L :=
  R.xRep 1 / toAffinePoint_28 W R

private def corollariesInProof_416 (s t u : L) : L :=
  s ^ 2 + 6 * W.c₄ * s * u + 8 * W.c₆ * t * u + 9 * W.c₄ ^ 2 * u ^ 2

private def corollariesInProof_469 (s t u : L) : L :=
  2 * t * s - 6 * W.c₄ * t * u - 8 * W.c₆ * u ^ 2

private def corollariesInProof_473 (s t u : L) : L :=
  t ^ 2 - 4 * s * u

private lemma xRepDistinct_7 (P Q : W.toAffine.Point) : ∃ μ : L, μ ≠ 0 ∧
    μ * (toAffinePoint_28 W (P + Q) * toAffinePoint_28 W (P - Q)) =
      corollariesInProof_416 W (toAffinePoint_28 W P * toAffinePoint_28 W Q)
        (toAffinePoint_28 W P * Q.xRep 1 + P.xRep 1 * toAffinePoint_28 W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * (toAffinePoint_28 W (P + Q) * (P - Q).xRep 1 + (P + Q).xRep 1 * toAffinePoint_28 W (P - Q)) =
      corollariesInProof_469 W (toAffinePoint_28 W P * toAffinePoint_28 W Q)
        (toAffinePoint_28 W P * Q.xRep 1 + P.xRep 1 * toAffinePoint_28 W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * ((P + Q).xRep 1 * (P - Q).xRep 1) =
      corollariesInProof_473 (toAffinePoint_28 W P * toAffinePoint_28 W Q)
        (toAffinePoint_28 W P * Q.xRep 1 + P.xRep 1 * toAffinePoint_28 W Q) (P.xRep 1 * Q.xRep 1) := by
  obtain ⟨τ, hτ, h⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Affine.Point.sym2x_eq, addSubMap, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, map_sub,
    map_pow, MvPolynomial.eval_X, map_mul, MvPolynomial.eval_C, Matrix.cons_val,
    Matrix.cons_val_one, map_add] at h0 h1 h2
  refine ⟨144 * τ, mul_ne_zero (by norm_num) hτ, ?_, ?_, ?_⟩
  · simp only [toAffinePoint_28, corollariesInProof_416, c₄, c₆]
    linear_combination 144 * (144 * h0 + 12 * W.b₂ * h1 + W.b₂ ^ 2 * h2) -
      5184 * (P.xRep 1 * Q.xRep 1) ^ 2 * W.b_relation
  · simp only [toAffinePoint_28, corollariesInProof_469, c₄, c₆]
    linear_combination 144 * (12 * h1 + 2 * W.b₂ * h2)
  · simp only [toAffinePoint_28, corollariesInProof_473]
    linear_combination 144 * h2

end Algebra

section MatrixReduceRelationPhaseData

variable {L : Type*} [Field L] {W : WeierstrassCurve L} {f : AbsoluteValue L ℝ}

private lemma addLeC_2 (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a + b) ≤ c :=
  (hf a b).trans (max_le ha hb)

private lemma subLeC_4 (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a - b) ≤ c := by
  rw [sub_eq_add_neg]
  exact addLeC_2 hf ha (by rwa [map_neg_eq_map])

private lemma nBound_5 (hf : IsNonarchimedean f) (n : ℕ) : f n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact addLeC_2 hf ih (by simp)

private lemma ofNatLeOne (hf : IsNonarchimedean f) (n : ℕ) [n.AtLeastTwo] :
    f (OfNat.ofNat n : L) ≤ 1 := by
  exact nBound_5 hf n

private lemma addNeXRep_2 [CharZero L] [DecidableEq L] (hf : IsNonarchimedean f) {ρ e : ℝ}
    (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (h6Impl : f W.c₆ ≤ ρ ^ 6) (he : ρ ^ 2 * e < 1)
    {R Q : W.toAffine.Point} (hR : toAffinePoint_28 W R ≠ 0) (hQ : toAffinePoint_28 W Q ≠ 0)
    (hEvalGt : f (xRepInProof_2 W R) ≤ e) (hQe : f (xRepInProof_2 W Q) ≤ e) :
    toAffinePoint_28 W (R + Q) ≠ 0 ∧ toAffinePoint_28 W (R - Q) ≠ 0 ∧
      f (xRepInProof_2 W (R + Q) + xRepInProof_2 W (R - Q) -
        2 * (xRepInProof_2 W R + xRepInProof_2 W Q)) ≤ ρ ^ 4 * e ^ 3 := by
  obtain ⟨μ, hμ, h0, h1, -⟩ := xRepDistinct_7 W R Q
  have castAddInProof_7 : R.xRep 1 = xRepInProof_2 W R * toAffinePoint_28 W R := (div_mul_cancel₀ _ hR).symm
  have hQx : Q.xRep 1 = xRepInProof_2 W Q * toAffinePoint_28 W Q := (div_mul_cancel₀ _ hQ).symm
  rw [castAddInProof_7, hQx] at h0 h1
  set a := toAffinePoint_28 W R
  set b := toAffinePoint_28 W Q
  set isLocalizationMk := xRepInProof_2 W R
  set placeValuation_2 := xRepInProof_2 W Q
  set S := isLocalizationMk + placeValuation_2 with hS
  set T := isLocalizationMk * placeValuation_2 with hT
  set g0Impl := 1 + 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 with hg0
  set g1 := 2 * S - 6 * W.c₄ * S * T - 8 * W.c₆ * T ^ 2 with hg1
  have e0 : μ * (toAffinePoint_28 W (R + Q) * toAffinePoint_28 W (R - Q)) = (a * b) ^ 2 * g0Impl := by
    rw [h0]; simp only [corollariesInProof_416, hg0, hS, hT]; ring
  have e1 : μ * (toAffinePoint_28 W (R + Q) * (R - Q).xRep 1 + (R + Q).xRep 1 * toAffinePoint_28 W (R - Q)) =
      (a * b) ^ 2 * g1 := by
    rw [h1]; simp only [corollariesInProof_469, hg1, hS, hT]; ring
  have he0 : 0 ≤ e := (AbsoluteValue.nonneg _ _).trans hEvalGt
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have dualInProof_2 : f S ≤ e := addLeC_2 hf hEvalGt hQe
  have submoduleInProof_51 : f T ≤ e ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul hEvalGt hQe (AbsoluteValue.nonneg _ _) he0
  have f4 := AbsoluteValue.nonneg f W.c₄
  have pairIdentity_2 := AbsoluteValue.nonneg f W.c₆
  have hAbsoluteValueIdentity_2 := AbsoluteValue.nonneg f S
  have powerSeries_23 := AbsoluteValue.nonneg f T
  have hr1 : ρ ^ 2 * e ≤ 1 := he.le
  have t1 : f (6 * W.c₄ * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul]
    calc f 6 * f W.c₄ * f T ≤ 1 * ρ ^ 4 * e ^ 2 := by
          gcongr
          exact ofNatLeOne hf 6
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr
      _ = ρ ^ 2 * e := mul_one _
  have t2 : f (8 * W.c₆ * S * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_mul]
    calc f 8 * f W.c₆ * f S * f T ≤ 1 * ρ ^ 6 * e * e ^ 2 := by
          gcongr
          exact ofNatLeOne hf 8
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have t3Impl : f (9 * W.c₄ ^ 2 * T ^ 2) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_pow, map_pow]
    calc f 9 * f W.c₄ ^ 2 * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * (e ^ 2) ^ 2 := by
          gcongr
          exact ofNatLeOne hf 9
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 3 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have hPowEqBy_626 : f (g0Impl - 1) ≤ ρ ^ 2 * e := by
    have : g0Impl - 1 = 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 := by
      rw [hg0]; ring
    rw [this]
    exact addLeC_2 hf (addLeC_2 hf t1 t2) t3Impl
  have hByIdentity_554 : 1 ≤ f g0Impl := by
    by_contra hlt
    rw [not_le] at hlt
    have : f (g0Impl - (g0Impl - 1)) ≤ max (f g0Impl) (ρ ^ 2 * e) :=
      subLeC_4 hf (le_max_left _ _) (hPowEqBy_626.trans (le_max_right _ _))
    rw [sub_sub_cancel, map_one] at this
    exact absurd this (not_le.mpr (max_lt hlt he))
  have hSplittingField : g0Impl ≠ 0 := by
    intro h
    rw [h, map_zero] at hByIdentity_554
    linarith
  have hab : (a * b) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero hR hQ)
  have hprodImpl : toAffinePoint_28 W (R + Q) * toAffinePoint_28 W (R - Q) ≠ 0 := by
    intro h
    rw [h, mul_zero] at e0
    exact mul_ne_zero hab hSplittingField e0.symm
  have hRangeEqSumNonneg := left_ne_zero_of_mul hprodImpl
  have hParIdentity_3 := right_ne_zero_of_mul hprodImpl
  refine ⟨hRangeEqSumNonneg, hParIdentity_3, ?_⟩
  have hkeyImpl : (xRepInProof_2 W (R + Q) + xRepInProof_2 W (R - Q)) * g0Impl = g1 := by
    have h' : (xRepInProof_2 W (R + Q) + xRepInProof_2 W (R - Q)) * ((a * b) ^ 2 * g0Impl) =
        (a * b) ^ 2 * g1 := by
      rw [← e0, ← e1]
      simp only [xRepInProof_2]
      field_simp
      ring
    have h'' : (a * b) ^ 2 * ((xRepInProof_2 W (R + Q) + xRepInProof_2 W (R - Q)) * g0Impl) =
        (a * b) ^ 2 * g1 := by
      rw [← h']; ring
    exact mul_left_cancel₀ hab h''
  have hdiff : xRepInProof_2 W (R + Q) + xRepInProof_2 W (R - Q) - 2 * (isLocalizationMk + placeValuation_2) =
      (g1 - 2 * S * g0Impl) / g0Impl := by
    rw [eq_div_iff hSplittingField, sub_mul, hkeyImpl]
  have hnum : g1 - 2 * S * g0Impl = -(18 * W.c₄ * S * T) - 8 * W.c₆ * T ^ 2 -
      16 * W.c₆ * S ^ 2 * T - 18 * W.c₄ ^ 2 * S * T ^ 2 := by
    rw [hg0, hg1]; ring
  have u1 : f (18 * W.c₄ * S * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul]
    calc f 18 * f W.c₄ * f S * f T ≤ 1 * ρ ^ 4 * e * e ^ 2 := by
          gcongr
          exact ofNatLeOne hf 18
      _ = ρ ^ 4 * e ^ 3 := by ring
  have primrecGtUnpair : f (8 * W.c₆ * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_pow]
    calc f 8 * f W.c₆ * f T ^ 2 ≤ 1 * ρ ^ 6 * (e ^ 2) ^ 2 := by
          gcongr
          exact ofNatLeOne hf 8
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have wittVector : f (16 * W.c₆ * S ^ 2 * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow]
    calc f 16 * f W.c₆ * f S ^ 2 * f T ≤ 1 * ρ ^ 6 * e ^ 2 * e ^ 2 := by
          gcongr
          exact ofNatLeOne hf 16
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have u4 : f (18 * W.c₄ ^ 2 * S * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc f 18 * f W.c₄ ^ 2 * f S * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * e * (e ^ 2) ^ 2 := by
          gcongr
          exact ofNatLeOne hf 18
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have hPowEqBy_484 : f (g1 - 2 * S * g0Impl) ≤ ρ ^ 4 * e ^ 3 := by
    rw [hnum]
    refine subLeC_4 hf (subLeC_4 hf (subLeC_4 hf ?_ primrecGtUnpair) wittVector) u4
    rwa [map_neg_eq_map]
  rw [hdiff, map_div₀]
  calc f (g1 - 2 * S * g0Impl) / f g0Impl ≤ f (g1 - 2 * S * g0Impl) / 1 := by
        gcongr
    _ ≤ ρ ^ 4 * e ^ 3 := by rw [div_one]; exact hPowEqBy_484

end MatrixReduceRelationPhaseData

section xRepInProof_9

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] {W : WeierstrassCurve L}
  {f : AbsoluteValue L ℝ}

private lemma xRepDistinct_2 (hf : IsNonarchimedean f) {ρ : ℝ} (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (h6Impl : f W.c₆ ≤ ρ ^ 6) {P : W.toAffine.Point}
    (hP : toAffinePoint_28 W P ≠ 0) (hPs : ρ ^ 2 * f (xRepInProof_2 W P) < 1) (n : ℕ) :
    toAffinePoint_28 W (n • P) ≠ 0 ∧
      f (xRepInProof_2 W (n • P) - (n : L) ^ 2 * xRepInProof_2 W P) ≤
        ρ ^ 4 * f (xRepInProof_2 W P) ^ 3 := by
  set e := f (xRepInProof_2 W P) with he
  have he0 : 0 ≤ e := AbsoluteValue.nonneg _ _
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have small : ∀ (R : W.toAffine.Point) (k : ℕ),
      f (xRepInProof_2 W R - (k : L) ^ 2 * xRepInProof_2 W P) ≤ ρ ^ 4 * e ^ 3 →
        f (xRepInProof_2 W R) ≤ e := by
    intro R k hR
    have hsplit : xRepInProof_2 W R = (xRepInProof_2 W R - (k : L) ^ 2 * xRepInProof_2 W P) +
        (k : L) ^ 2 * xRepInProof_2 W P := by ring
    rw [hsplit]
    refine addLeC_2 hf (hR.trans ?_) ?_
    · calc ρ ^ 4 * e ^ 3 = e * (ρ ^ 2 * e) ^ 2 := by ring
        _ ≤ e * 1 := by gcongr; exact pow_le_one₀ hr0 hPs.le
        _ = e := mul_one e
    · rw [map_mul, map_pow, ← he]
      calc f (k : L) ^ 2 * e ≤ 1 * e := by
            gcongr
            exact pow_le_one₀ (AbsoluteValue.nonneg _ _) (nBound_5 hf k)
        _ = e := one_mul e
  have pair : ∀ k : ℕ, (toAffinePoint_28 W (k • P) ≠ 0 ∧
      f (xRepInProof_2 W (k • P) - (k : L) ^ 2 * xRepInProof_2 W P) ≤ ρ ^ 4 * e ^ 3) ∧
      (toAffinePoint_28 W ((k + 1) • P) ≠ 0 ∧
      f (xRepInProof_2 W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * xRepInProof_2 W P) ≤
        ρ ^ 4 * e ^ 3) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp [toAffinePoint_28]
      · have h0 : xRepInProof_2 W ((0 : ℕ) • P) - ((0 : ℕ) : L) ^ 2 * xRepInProof_2 W P = 0 := by
          simp [xRepInProof_2]
        rw [h0, map_zero]
        positivity
      · simpa using hP
      · have h1 : xRepInProof_2 W ((0 + 1 : ℕ) • P) - ((0 + 1 : ℕ) : L) ^ 2 * xRepInProof_2 W P =
            0 := by
          simp
        rw [h1, map_zero]
        positivity
    | succ k ih =>
      obtain ⟨⟨-, hk⟩, ⟨hPowEqLeSelfPow_5, hk1Impl⟩⟩ := ih
      refine ⟨⟨hPowEqLeSelfPow_5, hk1Impl⟩, ?_⟩
      obtain ⟨hRangeEqSumNonneg, -, hE⟩ :=
        addNeXRep_2 hf hρ h4 h6Impl hPs (R := (k + 1) • P) (Q := P) hPowEqLeSelfPow_5 hP
        (small _ _ hk1Impl) le_rfl
      have e1 : (k + 1) • P + P = (k + 1 + 1) • P := (succ_nsmul P (k + 1)).symm
      have e2 : (k + 1) • P - P = k • P := by rw [succ_nsmul, add_sub_cancel_right]
      rw [e1, e2] at hE
      rw [e1] at hRangeEqSumNonneg
      refine ⟨hRangeEqSumNonneg, ?_⟩
      have hsplit :
          xRepInProof_2 W ((k + 1 + 1) • P) - ((k + 1 + 1 : ℕ) : L) ^ 2 * xRepInProof_2 W P =
          (xRepInProof_2 W ((k + 1 + 1) • P) + xRepInProof_2 W (k • P) -
            2 * (xRepInProof_2 W ((k + 1) • P) + xRepInProof_2 W P)) -
          (xRepInProof_2 W (k • P) - (k : L) ^ 2 * xRepInProof_2 W P) +
          2 * (xRepInProof_2 W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * xRepInProof_2 W P) := by
        push_cast
        ring
      rw [hsplit]
      refine addLeC_2 hf (subLeC_4 hf hE hk) ?_
      rw [map_mul]
      calc f 2 * f (xRepInProof_2 W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * xRepInProof_2 W P) ≤
            1 * (ρ ^ 4 * e ^ 3) := by
            gcongr
            exact ofNatLeOne hf 2
        _ = ρ ^ 4 * e ^ 3 := one_mul _
  exact (pair n).1

end xRepInProof_9

section PlaceImpl

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private noncomputable def absoluteValueInProof_11 : AbsoluteValue L ℝ :=
  w.adicAbv (show (1 : ℝ≥0) < 2 by norm_num)

private lemma isNonarchimedeanAbsoluteValue_6 : IsNonarchimedean (absoluteValueInProof_11 w) :=
  w.isNonarchimedean_adicAbv _

private lemma valuationSubringIffNorm (a b : L) :
    w.valuation L a ≤ w.valuation L b ↔ absoluteValueInProof_11 w a ≤ absoluteValueInProof_11 w b := by
  change _ ↔ (w.adicAbvDef _ a : ℝ) ≤ (w.adicAbvDef _ b : ℝ)
  rw [NNReal.coe_le_coe, HeightOneSpectrum.adicAbvDef, HeightOneSpectrum.adicAbvDef]
  exact ((WithZeroMulInt.toNNReal_strictMono (show (1 : ℝ≥0) < 2 by norm_num)).le_iff_le).symm

private lemma absoluteValueEqOne_2 {a : L} (ha : w.valuation L a = 1) : absoluteValueInProof_11 w a = 1 := by
  apply le_antisymm
  · rw [← map_one (absoluteValueInProof_11 w), ← valuationSubringIffNorm, ha, map_one]
  · rw [← map_one (absoluteValueInProof_11 w), ← valuationSubringIffNorm, ha, map_one]

end PlaceImpl

theorem absoluteValueHfdef : NumberFieldWeierstrassCurveCondition_20 := by
  intro L _ _ W w p x y h hΔ hp valuationInProof_87 h4 hpP
  classical
  set f := absoluteValueInProof_11 w with hfdefImpl
  have hf : IsNonarchimedean f := isNonarchimedeanAbsoluteValue_6 w
  have key := valuationSubringIffNorm w
  have hValuationIdentity_60 : f (2 * 3 * p) = 1 := by
    have := absoluteValueEqOne_2 w valuationInProof_87
    rwa [show (6 : L) = 2 * 3 by norm_num] at this
  rw [map_mul, map_mul] at hValuationIdentity_60
  have isUnitInProof_123 := ofNatLeOne hf (f := f) 2
  have hLtOfLeOfNeIdentity := ofNatLeOne hf (f := f) 3
  have hplImpl := nBound_5 hf (f := f) p
  have memComplSingletonIff := AbsoluteValue.nonneg f (2 : L)
  have hPowBound_74 := AbsoluteValue.nonneg f (3 : L)
  have hp0 := AbsoluteValue.nonneg f (p : L)
  have h2 : f 2 = 1 := by nlinarith [mul_le_mul hLtOfLeOfNeIdentity hplImpl hp0 zero_le_one]
  have h3 : f 3 = 1 := by nlinarith [mul_le_mul isUnitInProof_123 hplImpl hp0 zero_le_one]
  have hpf : f p = 1 := by nlinarith [mul_le_mul isUnitInProof_123 hLtOfLeOfNeIdentity hPowBound_74 zero_le_one]
  have hValuePos_39 : 0 < f W.Δ := AbsoluteValue.pos _ hΔ
  set ρ := f W.Δ ^ ((12 : ℕ) : ℝ)⁻¹ with hMaxSqrtEqMax
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hValuePos_39 _
  have hLtOfLtOfLeIdentity_20 : ρ ^ 12 = f W.Δ := Real.rpow_inv_natCast_pow hValuePos_39.le (by norm_num)
  have hc4Impl : f W.c₄ ≤ ρ ^ 4 := by
    have h4Impl := (key _ _).1 h4
    rw [map_pow, ← hLtOfLtOfLeIdentity_20] at h4Impl
    exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact h4Impl)
  have hc6Impl : f W.c₆ ≤ ρ ^ 6 := by
    have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    have hle : f (W.c₆ ^ 2) ≤ ρ ^ 12 := by
      rw [hrel]
      refine subLeC_4 hf ?_ ?_
      · rw [map_pow]
        calc f W.c₄ ^ 3 ≤ (ρ ^ 4) ^ 3 := by gcongr
          _ = ρ ^ 12 := by ring
      · rw [map_mul, hLtOfLtOfLeIdentity_20]
        calc f 1728 * f W.Δ ≤ 1 * f W.Δ := by gcongr; exact ofNatLeOne hf 1728
          _ = f W.Δ := one_mul _
    rw [map_pow] at hle
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact hle)
  have hX : f (12 * x + W.b₂) ≤ ρ ^ 2 := by
    by_contra hlt
    rw [not_le] at hlt
    have hdimLe_2 : toAffinePoint_28 W (Affine.Point.some x y h) = 12 * x + W.b₂ := by
      simp [toAffinePoint_28]
    have hClosedBallMembership : 12 * x + W.b₂ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hlt
      have : 0 < ρ ^ 2 := by positivity
      linarith
    have hinv : xRepInProof_2 W (Affine.Point.some x y h) = (12 * x + W.b₂)⁻¹ := by
      simp [xRepInProof_2, hdimLe_2]
    have hPs : ρ ^ 2 * f (xRepInProof_2 W (Affine.Point.some x y h)) < 1 := by
      rw [hinv, map_inv₀, ← div_eq_mul_inv, div_lt_one (AbsoluteValue.pos _ hClosedBallMembership)]
      exact hlt
    obtain ⟨-, hbound⟩ := xRepDistinct_2 hf hρ hc4Impl hc6Impl (hdimLe_2 ▸ hClosedBallMembership) hPs p
    rw [hpP, hinv] at hbound
    have hzeroImpl : xRepInProof_2 W (0 : W.toAffine.Point) = 0 := by simp [xRepInProof_2]
    rw [hzeroImpl, zero_sub, map_neg_eq_map, map_mul, map_pow, hpf, one_pow, one_mul] at hbound
    have he : 0 < f (12 * x + W.b₂)⁻¹ := AbsoluteValue.pos _ (inv_ne_zero hClosedBallMembership)
    have finsuppSingle_53 : ρ ^ 2 * f (12 * x + W.b₂)⁻¹ < 1 := hinv ▸ hPs
    have : ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 < f (12 * x + W.b₂)⁻¹ := by
      calc ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 =
            f (12 * x + W.b₂)⁻¹ * (ρ ^ 2 * f (12 * x + W.b₂)⁻¹) ^ 2 := by ring
        _ < f (12 * x + W.b₂)⁻¹ * 1 := by
          gcongr
          exact pow_lt_one₀ (by positivity) finsuppSingle_53 (by norm_num)
        _ = f (12 * x + W.b₂)⁻¹ := mul_one _
    linarith
  have hClosedBallMembership := AbsoluteValue.nonneg f (12 * x + W.b₂)
  refine ⟨?_, ?_⟩
  · rw [key, map_pow, ← hLtOfLtOfLeIdentity_20]
    calc f (12 * x + W.b₂) ^ 6 ≤ (ρ ^ 2) ^ 6 := by gcongr
      _ = ρ ^ 12 := by ring
  · have heq := (W.toAffine.equation_iff x y).mp h.1
    have hY : (432 : L) * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
        (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
      simp only [c₄, c₆, b₂, b₄, b₆]
      linear_combination 1728 * heq
    have hLogIdentity_47 : f 432 = 1 := by
      rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
      norm_num
    have hOneIdentity_12 : f (2 * y + W.a₁ * x + W.a₃) ^ 2 ≤ ρ ^ 6 := by
      have := congrArg f hY
      rw [map_mul, hLogIdentity_47, one_mul, map_pow] at this
      rw [this]
      refine subLeC_4 hf (subLeC_4 hf ?_ ?_) ?_
      · rw [map_pow]
        calc f (12 * x + W.b₂) ^ 3 ≤ (ρ ^ 2) ^ 3 := by gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul, map_mul]
        calc f 3 * f W.c₄ * f (12 * x + W.b₂) ≤ 1 * ρ ^ 4 * ρ ^ 2 := by
              gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul]
        calc f 2 * f W.c₆ ≤ 1 * ρ ^ 6 := by gcongr
          _ = ρ ^ 6 := one_mul _
    rw [key, map_pow, ← hLtOfLtOfLeIdentity_20]
    calc f (2 * y + W.a₁ * x + W.a₃) ^ 4 = (f (2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2 := by ring
      _ ≤ (ρ ^ 6) ^ 2 := by gcongr
      _ = ρ ^ 12 := by ring

end Corollaries
