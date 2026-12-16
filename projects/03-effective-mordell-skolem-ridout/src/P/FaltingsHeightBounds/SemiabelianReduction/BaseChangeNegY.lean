import P.FaltingsHeightBounds.SemiabelianReduction.DualCondition

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace hPHx

open Polynomial

variable {F : Type} [Field F]

lemma valuationLtR {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b < 1) :
    v (a * b) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ha) hb

lemma coeffValuation {v : Valuation F ℝ≥0} {a b : F} (ha : v a < 1) (hb : v b < 1) :
    v (a + b) < 1 :=
  v.map_add_lt ha hb

lemma coeffSubEqAddNeg {v : Valuation F ℝ≥0} {a b : F} (ha : v a < 1) (hb : v b < 1) :
    v (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact coeffValuation ha (by rwa [Valuation.map_neg])

lemma addNonneg_2 {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a + b) ≤ 1 :=
  (v.map_add a b).trans (max_le ha hb)

lemma isIntegralInProof_7 {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a - b) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact addNonneg_2 ha (by rwa [Valuation.map_neg])

lemma existsIsIntegral {v : Valuation F ℝ≥0} {a : F} (ha : v a ≤ 1) (k : ℕ) : v (a ^ k) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ zero_le ha

lemma integrableGtMeasure {v : Valuation F ℝ≥0} {a b : F} (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (a * b) ≤ 1 := by
  rw [map_mul]
  exact mul_le_one' ha hb

lemma oneBound_123 {v : Valuation F ℝ≥0} (q : F[X]) (d : ℕ) (hdegImpl : q.natDegree ≤ d)
    (hc : ∀ i, v (q.coeff i) ≤ 1) (hd : v (q.coeff d) = 1) {z : F} (hz : q.eval z = 0) :
    v z ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hpos : v z ^ d ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt))
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegImpl), Finset.sum_range_succ] at hz
  have htop : v (q.coeff d * z ^ d) = v z ^ d := by rw [map_mul, hd, one_mul, map_pow]
  have hrestImpl : v (∑ i ∈ Finset.range d, q.coeff i * z ^ i) < v (q.coeff d * z ^ d) := by
    rw [htop]
    refine Valuation.map_sum_lt v hpos fun i hi => ?_
    rw [map_mul, map_pow]
    calc v (q.coeff i) * v z ^ i ≤ 1 * v z ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le
      _ = v z ^ i := one_mul _
      _ < v z ^ d := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have := Valuation.map_add_eq_of_lt_right v hrestImpl
  rw [hz, map_zero, htop] at this
  exact hpos this.symm

lemma oneBound_320 {v : Valuation F ℝ≥0} {z b c : F} (hb : v b ≤ 1) (hc : v c ≤ 1)
    (h : z ^ 2 + b * z + c = 0) : v z ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h1 : v (b * z + c) ≤ v z := by
    refine (v.map_add _ _).trans (max_le ?_ (hc.trans hlt.le))
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le hb
  have h2 : v (z ^ 2) = v (b * z + c) := by
    rw [show z ^ 2 = -(b * z + c) by linear_combination h, Valuation.map_neg]
  rw [map_pow] at h2
  have h3 : v z < v z ^ 2 := by
    rw [sq]
    exact lt_mul_of_one_lt_right (lt_trans zero_lt_one hlt) hlt
  exact absurd (h2 ▸ h1) (not_le.mpr h3)

def pp {R : Type*} [CommRing R] (a1 A2 BallEncardCondition BallSigCondition : R) : R :=
  (a1 ^ 2 + 4 * A2) ^ 2 * a1 * BallSigCondition - (a1 ^ 2 + 4 * A2) ^ 2 * A2 * BallEncardCondition
    - 8 * a1 * (2 * BallSigCondition + a1 * BallEncardCondition) ^ 2 - 27 * BallEncardCondition ^ 3
    + 9 * (a1 ^ 2 + 4 * A2) * (2 * BallSigCondition + a1 * BallEncardCondition) * BallEncardCondition

def atTopElim {R : Type*} [CommRing R] (a1 A2 BallEncardCondition BallSigCondition : R) : R :=
  (a1 ^ 2 + 4 * A2) ^ 2 * BallSigCondition - 16 * (2 * BallSigCondition + a1 * BallEncardCondition) ^ 2

lemma powIdentity_580 {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : R)
    (h : y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) :
    W.Δ = (2 * y + W.a₁ * x + W.a₃) *
        pp W.a₁ (W.a₂ + 3 * x) (2 * y + W.a₁ * x + W.a₃)
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) +
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
        atTopElim W.a₁ (W.a₂ + 3 * x) (2 * y + W.a₁ * x + W.a₃)
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, pp, atTopElim]
  linear_combination (-(-(W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) ^ 3
    - 216 * (2 * y + W.a₁ * x + W.a₃) ^ 2
    - 432 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ - y ^ 2 - W.a₁ * x * y - W.a₃ * y)
    + 36 * (W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x))
      * (2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)
        + W.a₁ * (2 * y + W.a₁ * x + W.a₃)))) * h

lemma oneBound_245 {v : Valuation F ℝ≥0} {a b c d : F} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hd : v d ≤ 1) : v (pp a b c d) ≤ 1 := by
  have e : v.integer.subtype (pp (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩) =
      pp a b c d := by
    simp only [pp, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rfl
  rw [← e]
  exact (pp (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩).2

lemma oneBound_271 {v : Valuation F ℝ≥0} {a b c d : F} (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hd : v d ≤ 1) : v (atTopElim a b c d) ≤ 1 := by
  have e : v.integer.subtype (atTopElim (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩) =
      atTopElim a b c d := by
    simp only [atTopElim, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rfl
  rw [← e]
  exact (atTopElim (⟨a, ha⟩ : v.integer) ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩).2

lemma algebraMapLeOne_3 (v : Valuation F ℝ≥0) (k : ℤ) : v (algebraMap ℤ F k) ≤ 1 := by
  rw [eq_intCast]
  exact intCast_mem v.integer k

lemma hPAffineLe [DecidableEq F] (hN : Corollaries.WeierstrassCurveToAffineCondition_2) {v : Valuation F ℝ≥0}
    (W : WeierstrassCurve ℤ) (n : ℕ) (hn : v (n : F) = 1) {x y : F}
    (h : (W.baseChange F).toAffine.Nonsingular x y) (hP : n • Affine.Point.some x y h = 0) :
    v x ≤ 1 ∧ v y ≤ 1 := by
  have hP' : (n : ℤ) • Affine.Point.some x y h = 0 := by rw [natCast_zsmul]; exact hP
  have h0 := ((hN F (W.baseChange F) x y h n).1).1 (by convert hP')
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq] at h0
  have hx : v x ≤ 1 := by
    refine oneBound_123 (((W.ΨSq n).map (algebraMap ℤ F))) ((n : ℤ).natAbs ^ 2 - 1)
      ((Polynomial.natDegree_map_le).trans (W.natDegree_ΨSq_le n)) (fun i => ?_) ?_ ?_
    · rw [Polynomial.coeff_map]; exact algebraMapLeOne_3 v _
    · rw [Polynomial.coeff_map, WeierstrassCurve.coeff_ΨSq]
      simp [hn]
    · exact h0
  refine ⟨hx, ?_⟩
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  have ha : ∀ k : ℤ, v (algebraMap ℤ F k) ≤ 1 := algebraMapLeOne_3 v
  refine oneBound_320 (b := (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
    (c := -(x ^ 3 + (W.baseChange F).a₂ * x ^ 2 + (W.baseChange F).a₄ * x
      + (W.baseChange F).a₆)) (addNonneg_2 (integrableGtMeasure (ha _) hx) (ha _)) ?_ (by linear_combination heq)
  rw [Valuation.map_neg]
  exact addNonneg_2 (addNonneg_2 (addNonneg_2 (existsIsIntegral hx 3) (integrableGtMeasure (ha _) (existsIsIntegral hx 2)))
    (integrableGtMeasure (ha _) hx)) (ha _)

end hPHx

theorem hPHx : CorollariesDualCondition := by
  intro hN F _ _ v W n x y x' y' h h' hΔ hn hP
  refine ⟨hPHx.hPAffineLe hN W n hn h hP, fun hP' hdx hdy => ?_⟩
  obtain ⟨hx, hy⟩ := hPHx.hPAffineLe hN W n hn h hP
  obtain ⟨hx', hy'⟩ := hPHx.hPAffineLe hN W n hn h' hP'
  have ha : ∀ k : ℤ, v (algebraMap ℤ F k) ≤ 1 := hPHx.algebraMapLeOne_3 v
  have h1 : v (W.baseChange F).a₁ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁]; exact ha _
  have h2 : v (W.baseChange F).a₂ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂]; exact ha _
  have h3 : v (W.baseChange F).a₃ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃]; exact ha _
  have h4 : v (W.baseChange F).a₄ ≤ 1 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄]; exact ha _
  by_contra hNeInProof
  have hxy : ¬(x = x' ∧
      y = (W.baseChange F).toAffine.negY x' ((W.baseChange F).toAffine.negY x' y')) := by
    rw [WeierstrassCurve.Affine.negY_negY]
    exact fun e => hNeInProof ⟨e.1.symm, e.2.symm⟩
  have hsum : n • Affine.Point.some _ _ (WeierstrassCurve.Affine.nonsingular_add h
      ((WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h') hxy) = 0 := by
    rw [← Affine.Point.add_some hxy (h₁ := h)
        (h₂ := (WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h'),
      ← Affine.Point.neg_some h', smul_add, smul_neg, hP, hP',
      neg_zero, add_zero]
  have hx3 := (hPHx.hPAffineLe hN W n hn _ hsum).1
  set ℓ := (W.baseChange F).toAffine.slope x x' y ((W.baseChange F).toAffine.negY x' y') with contDiffAtInProof_19
  have hℓ : v ℓ ≤ 1 := by
    refine hPHx.oneBound_320 (b := (W.baseChange F).a₁)
      (c := -((W.baseChange F).toAffine.addX x x' ℓ + (W.baseChange F).a₂ + x + x')) h1 ?_ ?_
    · rw [Valuation.map_neg]
      exact hPHx.addNonneg_2 (hPHx.addNonneg_2
        (hPHx.addNonneg_2 hx3 h2) hx) hx'
    · simp only [WeierstrassCurve.Affine.addX]
      ring
  have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
  have heq' := (WeierstrassCurve.Affine.equation_iff x' y').mp h'.1
  have finsuppSingle_53 : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 ∧
      v (3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
        - (W.baseChange F).a₁ * y) < 1 := by
    have hSubEqValuation : v (x - x') < 1 := by rwa [Valuation.map_sub_swap]
    by_cases hX : x = x'
    · have hyneImpl : y ≠ y' := fun e => hNeInProof ⟨hX.symm, e.symm⟩
      have hYEqBaseChange : y = (W.baseChange F).toAffine.negY x' y' :=
        (WeierstrassCurve.Affine.Y_eq_of_X_eq h.1 h'.1 hX).resolve_left hyneImpl
      have hA3 : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ = -(y' - y) := by
        simp only [WeierstrassCurve.Affine.negY] at hYEqBaseChange
        linear_combination hYEqBaseChange + (W.baseChange F).a₁ * hX
      have hEquivIdentity : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 := by
        rwa [hA3, Valuation.map_neg]
      have hCoeffNeOneNeZero : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ ≠ 0 := by
        rw [hA3, neg_ne_zero, sub_ne_zero]
        exact fun e => hyneImpl e.symm
      have hynImpl : y ≠ (W.baseChange F).toAffine.negY x' ((W.baseChange F).toAffine.negY x' y') := by
        rw [WeierstrassCurve.Affine.negY_negY]; exact hyneImpl
      have hslImpl := WeierstrassCurve.Affine.slope_of_Y_ne hX hynImpl
      rw [← contDiffAtInProof_19] at hslImpl
      have hden : y - (W.baseChange F).toAffine.negY x y =
          2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ := by
        simp only [WeierstrassCurve.Affine.negY]; ring
      rw [hden] at hslImpl
      have frameInProof_4 : 3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y =
            ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) := by
        rw [hslImpl, div_mul_cancel₀ _ hCoeffNeOneNeZero]
      exact ⟨hEquivIdentity, by rw [frameInProof_4]; exact hPHx.valuationLtR hℓ hEquivIdentity⟩
    · have hd : x - x' ≠ 0 := sub_ne_zero.mpr hX
      have hslImpl := WeierstrassCurve.Affine.slope_of_X_ne (W := (W.baseChange F).toAffine)
        (y₁ := y) (y₂ := (W.baseChange F).toAffine.negY x' y') hX
      rw [← contDiffAtInProof_19] at hslImpl
      have hl : ℓ * (x - x') = y - (W.baseChange F).toAffine.negY x' y' := by
        rw [hslImpl, div_mul_cancel₀ _ hd]
      have hBaseChangeEqAdd : (W.baseChange F).toAffine.negY x' y' = y + ℓ * (x' - x) := by
        linear_combination hl
      have hWeierstrassCurveIdentity_2 := (WeierstrassCurve.Affine.equation_iff _ _).mp
        ((WeierstrassCurve.Affine.nonsingular_neg x' y').mpr h').1
      rw [hBaseChangeEqAdd] at hWeierstrassCurveIdentity_2
      simp only [WeierstrassCurve.Affine.negY] at hl
      have hA3 : 2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃ =
          ℓ * (x - x') - (y' - y) - (W.baseChange F).a₁ * (x' - x) := by
        linear_combination -hl
      have hEquivIdentity : v (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃) < 1 := by
        rw [hA3]
        exact hPHx.coeffSubEqAddNeg (hPHx.coeffSubEqAddNeg
          (hPHx.valuationLtR hℓ hSubEqValuation) hdy) (hPHx.valuationLtR h1 hdx)
      have hkeyImpl : (x' - x) * (3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y - ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
          - (x' - x) * (ℓ ^ 2 + (W.baseChange F).a₁ * ℓ - 3 * x - (x' - x) - (W.baseChange F).a₂))
          = 0 := by
        linear_combination heq - hWeierstrassCurveIdentity_2
      have frameInProof_4 := (mul_eq_zero.mp hkeyImpl).resolve_left (sub_ne_zero.mpr (Ne.symm hX))
      have hBaseChange_12 : 3 * x ^ 2 + 2 * (W.baseChange F).a₂ * x + (W.baseChange F).a₄
          - (W.baseChange F).a₁ * y = ℓ * (2 * y + (W.baseChange F).a₁ * x + (W.baseChange F).a₃)
          + (ℓ ^ 2 + (W.baseChange F).a₁ * ℓ - 3 * x - (x' - x) - (W.baseChange F).a₂)
            * (x' - x) := by
        linear_combination frameInProof_4
      refine ⟨hEquivIdentity, ?_⟩
      rw [hBaseChange_12]
      refine hPHx.coeffValuation (hPHx.valuationLtR hℓ hEquivIdentity)
        (hPHx.valuationLtR ?_ hdx)
      have hValuationEqBy_5 : v (3 * x) ≤ 1 :=
        hPHx.integrableGtMeasure (by simpa using hPHx.algebraMapLeOne_3 v 3) hx
      exact hPHx.isIntegralInProof_7 (hPHx.isIntegralInProof_7 (hPHx.isIntegralInProof_7
        (hPHx.addNonneg_2 (hPHx.existsIsIntegral hℓ 2)
          (hPHx.integrableGtMeasure h1 hℓ)) hValuationEqBy_5) (hPHx.isIntegralInProof_7 hx' hx)) h2
  have hD := hPHx.powIdentity_580 (W.baseChange F) x y heq
  have hValueNeZero_15 : (W.baseChange F).Δ = algebraMap ℤ F W.Δ := WeierstrassCurve.map_Δ _ _
  rw [hValueNeZero_15, eq_intCast] at hD
  have hA2 : v ((W.baseChange F).a₂ + 3 * x) ≤ 1 := hPHx.addNonneg_2 h2
    (hPHx.integrableGtMeasure (by simpa using hPHx.algebraMapLeOne_3 v 3) hx)
  have hpp := hPHx.oneBound_245 h1 hA2 finsuppSingle_53.1.le finsuppSingle_53.2.le
  have hqqImpl := hPHx.oneBound_271 h1 hA2 finsuppSingle_53.1.le finsuppSingle_53.2.le
  have hlt : v ((W.Δ : ℤ) : F) < 1 := by
    rw [hD]
    refine hPHx.coeffValuation ?_ ?_
    · rw [mul_comm]
      exact hPHx.valuationLtR hpp finsuppSingle_53.1
    · rw [mul_comm]
      exact hPHx.valuationLtR hqqImpl finsuppSingle_53.2
  rw [hΔ] at hlt
  exact lt_irrefl _ hlt

end Arithmetic.AbelianHeights.Semiabelian
