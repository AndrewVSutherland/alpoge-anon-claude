module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CardConditionCondition

@[expose] public section

namespace Corollaries.EllipticTranscendence

open WeierstrassCurve Polynomial
open scoped Classical

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : WeierstrassCurve K}

private def Integral (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) : Prop :=
  v W.a₁ ≤ 1 ∧ v W.a₂ ≤ 1 ∧ v W.a₃ ≤ 1 ∧ v W.a₄ ≤ 1 ∧ v W.a₆ ≤ 1

private lemma addLeC_3 (hvImpl : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a ≤ c) (hb : v b ≤ c) :
    v (a + b) ≤ c :=
  (hvImpl a b).trans (max_le ha hb)

private lemma subLeC_3 (hvImpl : IsNonarchimedean v) {a b : K} {c : ℝ} (ha : v a ≤ c) (hb : v b ≤ c) :
    v (a - b) ≤ c := by
  rw [sub_eq_add_neg]
  exact addLeC_3 hvImpl ha (by rwa [v.map_neg])

private lemma mulLeA_2 {c a : K} {A : ℝ} (hc : v c ≤ 1) (ha : v a ≤ A) : v (c * a) ≤ A := by
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg a) hc).trans ha

private lemma mulBoundInProof_120 {a b : K} {A B : ℝ} (ha : v a ≤ A) (hb : v b ≤ B) (hA : 0 ≤ A) :
    v (a * b) ≤ A * B := by
  rw [map_mul]
  exact mul_le_mul ha hb (v.nonneg b) hA

private lemma valuationLeOne_22 (hvImpl : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 :=
  hvImpl.apply_natCast_le_one (by simp) (by simp)

private lemma addIdentity_268 (hvImpl : IsNonarchimedean v) {a b : K} (h : v b < v a) : v (a + b) = v a :=
  hvImpl.add_eq_left_of_lt (fun c => v.map_neg c) h

private lemma powIdentity_671 (hvImpl : IsNonarchimedean v) (hW : Integral v W) {x y : K}
    (h : W.toAffine.Equation x y) (hx : 1 < v x) : v y ^ 2 = v x ^ 3 := by
  obtain ⟨h1, h2, h3, h4, h6Impl⟩ := hW
  rw [Affine.equation_iff] at h
  have hx0 : 0 ≤ v x := v.nonneg x
  have h23 : v x ^ 2 < v x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  have hx2 : 1 ≤ v x ^ 2 := one_le_pow₀ hx.le
  have hB : v (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ≤ v x ^ 2 := by
    refine addLeC_3 hvImpl (addLeC_3 hvImpl ?_ ?_) (h6Impl.trans hx2)
    · exact mulLeA_2 h2 (by rw [map_pow])
    · exact mulLeA_2 h4 (by nlinarith)
  have hR : v (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = v x ^ 3 := by
    rw [show x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ = x ^ 3 + (W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) by ring,
      addIdentity_268 hvImpl (by rw [map_pow]; linarith), map_pow]
  have hL := congrArg v h
  rw [hR] at hL
  rcases le_or_gt (v y) (v x) with hyx | hyx
  · exfalso
    have hy0 : 0 ≤ v y := v.nonneg y
    have : v (y ^ 2 + W.a₁ * x * y + W.a₃ * y) ≤ v x ^ 2 := by
      refine addLeC_3 hvImpl (addLeC_3 hvImpl ?_ ?_) ?_
      · rw [map_pow]; exact pow_le_pow_left₀ hy0 hyx 2
      · rw [mul_assoc]; exact mulLeA_2 h1 (by rw [map_mul]; nlinarith)
      · exact mulLeA_2 h3 (by nlinarith)
    linarith
  · have hy1 : 1 < v y := hx.trans hyx
    have : v (y ^ 2 + W.a₁ * x * y + W.a₃ * y) = v y ^ 2 := by
      rw [show y ^ 2 + W.a₁ * x * y + W.a₃ * y = y ^ 2 + (W.a₁ * (x * y) + W.a₃ * y) by ring,
        addIdentity_268 hvImpl, map_pow]
      rw [map_pow]
      refine lt_of_le_of_lt (addLeC_3 hvImpl (c := v x * v y) ?_ ?_) ?_
      · exact mulLeA_2 h1 (by rw [map_mul])
      · exact mulLeA_2 h3 (by nlinarith)
      · nlinarith
    rw [← this, hL]

private lemma sqrtBound (hvImpl : IsNonarchimedean v) (hW : Integral v W) {x y : K}
    (h : W.toAffine.Equation x y) (hx : 1 < v x) :
    y ≠ 0 ∧ v x < v y ∧ v (x / y) ^ 2 * v x = 1 ∧ v y⁻¹ = v (x / y) ^ 3 ∧ 0 < v (x / y) ∧
      v (x / y) < 1 := by
  have hs := powIdentity_671 hvImpl hW h hx
  have hx0 : 0 < v x := by linarith
  have hy0 : 0 < v y := by
    by_contra hy; have : v y = 0 := le_antisymm (not_lt.mp hy) (v.nonneg y)
    rw [this] at hs; nlinarith [pow_pos hx0 3]
  have hyneImpl : y ≠ 0 := fun hy => by simp [hy] at hy0
  have hxy : v x < v y := by
    by_contra hle; push Not at hle
    nlinarith [pow_le_pow_left₀ hy0.le hle 2, pow_lt_pow_right₀ hx (by norm_num : 2 < 3)]
  have h1 : v (x / y) ^ 2 * v x = 1 := by
    rw [map_div₀, div_pow, div_mul_eq_mul_div, hs, ← pow_succ, div_self (by positivity)]
  refine ⟨hyneImpl, hxy, h1, ?_, by rw [map_div₀]; positivity, ?_⟩
  · rw [map_inv₀, map_div₀, div_pow, ← hs]
    field_simp
  · rw [map_div₀, div_lt_one hy0]; exact hxy

private lemma toAffineLePow (hvImpl : IsNonarchimedean v) (hW : Integral v W) {x y : K}
    (h : W.toAffine.Equation x y) (hx : 1 < v x) :
    v (x / y + x / W.toAffine.negY x y) ≤ v (x / y) ^ 2 := by
  obtain ⟨hyneImpl, hxy, -, -, -, -⟩ := sqrtBound hvImpl hW h hx
  obtain ⟨h1, -, h3, -, -⟩ := hW
  have hc : v (W.a₁ * x + W.a₃) ≤ v x := addLeC_3 hvImpl (mulLeA_2 h1 le_rfl) (h3.trans hx.le)
  have hn : W.toAffine.negY x y = -(y + (W.a₁ * x + W.a₃)) := by simp [Affine.negY]; ring
  have submoduleZMod_125 : v (W.toAffine.negY x y) = v y := by
    rw [hn, v.map_neg, addIdentity_268 hvImpl (hc.trans_lt hxy)]
  have hn0Impl : W.toAffine.negY x y ≠ 0 := by
    intro h0; rw [h0, map_zero] at submoduleZMod_125; exact hyneImpl (v.eq_zero.mp submoduleZMod_125.symm)
  have he : x / y + x / W.toAffine.negY x y = -(x * (W.a₁ * x + W.a₃)) / (y * W.toAffine.negY x y) := by
    rw [div_add_div _ _ hyneImpl hn0Impl]
    congr 1
    rw [hn]; ring
  rw [he, map_div₀, v.map_neg, map_mul, map_mul, submoduleZMod_125, map_div₀, div_pow]
  rw [sq, sq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (v.nonneg x)) (by positivity)

private lemma powEqZero_30 {x y : K} (hy : y ≠ 0) (h : W.toAffine.Equation x y) :
    y⁻¹ + W.a₁ * (x / y) * y⁻¹ + W.a₃ * y⁻¹ ^ 2 - (x / y) ^ 3 - W.a₂ * (x / y) ^ 2 * y⁻¹ -
      W.a₄ * (x / y) * y⁻¹ ^ 2 - W.a₆ * y⁻¹ ^ 3 = 0 := by
  rw [Affine.equation_iff'] at h
  calc _ = (y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) / y ^ 3 := by
        field_simp; ring
    _ = 0 := by rw [h, zero_div]

private lemma powBoundInProof_1758 {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) {m n : ℕ} (h : m ≤ n) : r ^ n ≤ r ^ m :=
  pow_le_pow_of_le_one hr0 hr.le h

private lemma mulNePow (hvImpl : IsNonarchimedean v) (hW : Integral v W) {x₁ y₁ x₂ y₂ ℓ : K} {r : ℝ}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂) (hx₁ : 1 < v x₁)
    (hx₂ : 1 < v x₂) (hr₁ : v (x₁ / y₁) ≤ r) (hr₂ : v (x₂ / y₂) ≤ r) (hr : r < 1) (hNeInProof : x₁ ≠ x₂)
    (hℓ : ℓ * (x₁ - x₂) = y₁ - y₂) :
    y₁ - ℓ * x₁ ≠ 0 ∧ v (ℓ / (y₁ - ℓ * x₁)) ≤ r ^ 2 ∧ v (y₁ - ℓ * x₁)⁻¹ ≤ r ^ 3 := by
  obtain ⟨hy₁, -, -, hw₁, -, -⟩ := sqrtBound hvImpl hW h₁ hx₁
  obtain ⟨hy₂, -, -, hw₂, -, -⟩ := sqrtBound hvImpl hW h₂ hx₂
  have hr0 : 0 ≤ r := (v.nonneg _).trans hr₁
  have hF₁ := powEqZero_30 hy₁ h₁
  have hF₂ := powEqZero_30 hy₂ h₂
  obtain ⟨h1, h2, h3, h4, h6Impl⟩ := hW
  have hx12 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hNeInProof
  set z₁ := x₁ / y₁ with hz₁
  set z₂ := x₂ / y₂ with hz₂
  set w₁ := y₁⁻¹ with negYInProof_5
  set w₂ := y₂⁻¹ with negYInProof_2
  have r32 := powBoundInProof_1758 hr0 hr (by norm_num : 2 ≤ 3)
  have hSDvdSub := powBoundInProof_1758 hr0 hr (by norm_num : 1 ≤ 2)
  rw [pow_one] at hSDvdSub
  have hInrEqAeval : v w₁ ≤ r ^ 3 := hw₁ ▸ pow_le_pow_left₀ (v.nonneg _) hr₁ 3
  have hPowEqPowLePowLeft_50 : v w₂ ≤ r ^ 3 := hw₂ ▸ pow_le_pow_left₀ (v.nonneg _) hr₂ 3
  have hDistEqMulLeMulOfNonnegRight : v w₁ ≤ r := hInrEqAeval.trans (r32.trans hSDvdSub)
  have hMetricIdentity_7 : v w₂ ≤ r := hPowEqPowLePowLeft_50.trans (r32.trans hSDvdSub)
  have hws : v (w₁ + w₂) ≤ r := addLeC_3 hvImpl hDistEqMulLeMulOfNonnegRight hMetricIdentity_7
  have hrrImpl : r * r ≤ r := by nlinarith
  set B := 1 + W.a₁ * z₂ + W.a₃ * (w₁ + w₂) - W.a₂ * z₂ ^ 2 - W.a₄ * (z₂ * (w₁ + w₂)) -
    W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) with hB
  set A := W.a₁ * w₁ - (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2) - W.a₂ * ((z₁ + z₂) * w₁) - W.a₄ * w₁ ^ 2 with hA
  have hAB : (w₁ - w₂) * B = -((z₁ - z₂) * A) := by linear_combination hF₁ - hF₂
  have hB1 : v (B - 1) ≤ r := by
    have e : B - 1 = W.a₁ * z₂ + W.a₃ * (w₁ + w₂) - W.a₂ * z₂ ^ 2 - W.a₄ * (z₂ * (w₁ + w₂)) -
        W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) := by rw [hB]; ring
    rw [e]
    refine subLeC_3 hvImpl (subLeC_3 hvImpl (subLeC_3 hvImpl (addLeC_3 hvImpl (mulLeA_2 h1 hr₂)
      (mulLeA_2 h3 hws)) (mulLeA_2 h2 ?_)) (mulLeA_2 h4 ?_)) (mulLeA_2 h6Impl ?_)
    · rw [sq]; exact (mulBoundInProof_120 hr₂ hr₂ hr0).trans hrrImpl
    · exact (mulBoundInProof_120 hr₂ hws hr0).trans hrrImpl
    · refine addLeC_3 hvImpl (addLeC_3 hvImpl ?_ ?_) ?_
      · rw [sq]; exact (mulBoundInProof_120 hDistEqMulLeMulOfNonnegRight hDistEqMulLeMulOfNonnegRight hr0).trans hrrImpl
      · exact (mulBoundInProof_120 hDistEqMulLeMulOfNonnegRight hMetricIdentity_7 hr0).trans hrrImpl
      · rw [sq]; exact (mulBoundInProof_120 hMetricIdentity_7 hMetricIdentity_7 hr0).trans hrrImpl
  have integralClosureAdjoin : v B = 1 := by
    rw [show B = 1 + (B - 1) by ring, addIdentity_268 hvImpl (by rw [map_one]; linarith), map_one]
  have hB0 : B ≠ 0 := fun h0 => by rw [h0, map_zero] at integralClosureAdjoin; exact zero_ne_one integralClosureAdjoin
  have algebraMapInProof_153 : v A ≤ r ^ 2 := by
    have hz : ∀ a b : K, v a ≤ r → v b ≤ r → v (a * b) ≤ r ^ 2 := fun a b ha hb => by
      rw [sq]; exact mulBoundInProof_120 ha hb hr0
    refine subLeC_3 hvImpl (subLeC_3 hvImpl (subLeC_3 hvImpl (mulLeA_2 h1 (hInrEqAeval.trans r32)) ?_)
      (mulLeA_2 h2 ?_)) (mulLeA_2 h4 ?_)
    · refine addLeC_3 hvImpl (addLeC_3 hvImpl ?_ (hz _ _ hr₁ hr₂)) ?_
      · rw [sq]; exact hz _ _ hr₁ hr₁
      · rw [sq]; exact hz _ _ hr₂ hr₂
    · exact hz _ _ (addLeC_3 hvImpl hr₁ hr₂) hDistEqMulLeMulOfNonnegRight
    · rw [sq]; exact hz _ _ hDistEqMulLeMulOfNonnegRight hDistEqMulLeMulOfNonnegRight
  have hxz₁ : x₁ = z₁ * y₁ := by rw [hz₁]; field_simp
  have hxz₂ : x₂ = z₂ * y₂ := by rw [hz₂]; field_simp
  have hPowEqHG : z₁ - z₂ ≠ 0 := by
    intro h0
    have hw : w₁ - w₂ = 0 := by
      have := hAB; rw [h0, zero_mul, neg_zero] at this
      exact (mul_eq_zero.mp this).resolve_right hB0
    have hy : y₁ = y₂ := inv_injective (sub_eq_zero.mp hw)
    exact hNeInProof (by rw [hxz₁, hxz₂, sub_eq_zero.mp h0, hy])
  have hPowEqBy_670 : v (w₂ - w₁) ≤ r ^ 2 * v (z₁ - z₂) := by
    have e := congrArg v hAB
    rw [map_mul, integralClosureAdjoin, mul_one, v.map_neg, map_mul] at e
    rw [← neg_sub, v.map_neg, e, mul_comm]
    exact mul_le_mul_of_nonneg_right algebraMapInProof_153 (v.nonneg _)
  have hν : (y₁ - ℓ * x₁) * (x₁ - x₂) = x₁ * y₂ - x₂ * y₁ := by linear_combination (-x₁) * hℓ
  have hD : x₁ * y₂ - x₂ * y₁ = y₁ * y₂ * (z₁ - z₂) := by rw [hz₁, hz₂]; field_simp
  have realInProof_32 : y₁ - ℓ * x₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, hD] at hν
    exact mul_ne_zero (mul_ne_zero hy₁ hy₂) hPowEqHG hν.symm
  have distMvPolynomial : z₁ - z₂ = (y₁ - ℓ * x₁) * (x₁ - x₂) / (y₁ * y₂) := by
    rw [hν, hD]; field_simp
  have hValuationEqOne_3 : 0 < v (z₁ - z₂) := v.pos hPowEqHG
  have hl : ℓ / (y₁ - ℓ * x₁) * (z₁ - z₂) = w₂ - w₁ := by
    calc ℓ / (y₁ - ℓ * x₁) * (z₁ - z₂) = ℓ * (x₁ - x₂) / (y₁ * y₂) := by rw [distMvPolynomial]; field_simp
      _ = w₂ - w₁ := by rw [hℓ, negYInProof_5, negYInProof_2]; field_simp
  have hm : (y₁ - ℓ * x₁)⁻¹ * (z₁ - z₂) = (z₁ - z₂) * w₂ + z₂ * (w₂ - w₁) := by
    calc (y₁ - ℓ * x₁)⁻¹ * (z₁ - z₂) = (x₁ - x₂) / (y₁ * y₂) := by rw [distMvPolynomial]; field_simp
      _ = (z₁ - z₂) * w₂ + z₂ * (w₂ - w₁) := by rw [hz₁, hz₂, negYInProof_5, negYInProof_2]; field_simp; ring
  refine ⟨realInProof_32, ?_, ?_⟩
  · have e := congrArg v hl
    rw [map_mul] at e
    have : v (ℓ / (y₁ - ℓ * x₁)) * v (z₁ - z₂) ≤ r ^ 2 * v (z₁ - z₂) := e ▸ hPowEqBy_670
    exact le_of_mul_le_mul_right this hValuationEqOne_3
  · have e := congrArg v hm
    rw [map_mul] at e
    have : v (y₁ - ℓ * x₁)⁻¹ * v (z₁ - z₂) ≤ r ^ 3 * v (z₁ - z₂) := by
      rw [e]
      refine addLeC_3 hvImpl ?_ ?_
      · rw [map_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hPowEqPowLePowLeft_50 (v.nonneg _)
      · rw [map_mul]
        calc v z₂ * v (w₂ - w₁) ≤ r * (r ^ 2 * v (z₁ - z₂)) :=
              mul_le_mul hr₂ hPowEqBy_670 (v.nonneg _) hr0
          _ = r ^ 3 * v (z₁ - z₂) := by ring
    exact le_of_mul_le_mul_right this hValuationEqOne_3

private lemma tangentImpl (hvImpl : IsNonarchimedean v) (hW : Integral v W) {x y ℓ : K} {r : ℝ}
    (h : W.toAffine.Equation x y) (hx : 1 < v x) (hr₁ : v (x / y) ≤ r)
    (hd : y ≠ W.toAffine.negY x y)
    (hℓ : ℓ * (y - W.toAffine.negY x y) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) :
    y - ℓ * x ≠ 0 ∧ v (ℓ / (y - ℓ * x)) ≤ r ^ 2 ∧ v (y - ℓ * x)⁻¹ ≤ r ^ 3 := by
  obtain ⟨hy0, hxy, -, hw, -, -⟩ := sqrtBound hvImpl hW h hx
  have hs := powIdentity_671 hvImpl hW h hx
  obtain ⟨h1, h2, h3, h4, h6Impl⟩ := hW
  have hdn : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by simp [Affine.negY]; ring
  rw [hdn] at hℓ
  have hd0Impl : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [← hdn]; exact sub_ne_zero.mpr hd
  rw [Affine.equation_iff] at h
  have hvy : 1 < v y := hx.trans hxy
  have hx0 : 0 ≤ v x := v.nonneg x
  have hQ : (y - ℓ * x) * (2 * y + W.a₁ * x + W.a₃) = -y ^ 2 + (-(W.a₁ * (x * y)) - 2 * (W.a₃ * y) +
      W.a₂ * x ^ 2 + 2 * (W.a₄ * x) + 3 * W.a₆) := by
    linear_combination (-x) * hℓ + 3 * h
  set R := -(W.a₁ * (x * y)) - 2 * (W.a₃ * y) + W.a₂ * x ^ 2 + 2 * (W.a₄ * x) + 3 * W.a₆ with hR
  have hc : v x * v y < v y ^ 2 := by rw [sq]; exact mul_lt_mul_of_pos_right hxy (by linarith)
  have hRb : v R ≤ v x * v y := by
    have n2Impl : v (2 : K) ≤ 1 := by simpa using valuationLeOne_22 hvImpl 2
    have toNNRealSubmodule : v (3 : K) ≤ 1 := by simpa using valuationLeOne_22 hvImpl 3
    have hyc : v y ≤ v x * v y := le_mul_of_one_le_left (by linarith) hx.le
    have hxc : v x ≤ v x * v y := le_mul_of_one_le_right hx0 hvy.le
    refine addLeC_3 hvImpl (addLeC_3 hvImpl (addLeC_3 hvImpl (subLeC_3 hvImpl ?_ ?_) ?_) ?_) ?_
    · rw [v.map_neg]; exact mulLeA_2 h1 (by rw [map_mul])
    · exact mulLeA_2 n2Impl (mulLeA_2 h3 hyc)
    · refine mulLeA_2 h2 ?_
      rw [map_pow, sq]; exact mul_le_mul_of_nonneg_left hxy.le hx0
    · exact mulLeA_2 n2Impl (mulLeA_2 h4 hxc)
    · exact mulLeA_2 toNNRealSubmodule (h6Impl.trans (by nlinarith))
  have hValuationLtOne_3 : v (-y ^ 2 + R) = v y ^ 2 := by
    rw [addIdentity_268 hvImpl (by rw [v.map_neg, map_pow]; linarith), v.map_neg, map_pow]
  have hAevalGtElim : -y ^ 2 + R ≠ 0 := by
    intro h0; rw [h0, map_zero] at hValuationLtOne_3; nlinarith
  have realInProof_32 : y - ℓ * x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hQ; exact hAevalGtElim hQ.symm
  have hPowIdentity_447 : 0 < v y ^ 2 := by positivity
  refine ⟨realInProof_32, ?_, ?_⟩
  · have e : ℓ / (y - ℓ * x) = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (-y ^ 2 + R) := by
      rw [← hQ, ← hℓ, mul_div_mul_right _ _ hd0Impl]
    have hn : v (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) ≤ v x ^ 2 := by
      have n2Impl : v (2 : K) ≤ 1 := by simpa using valuationLeOne_22 hvImpl 2
      have toNNRealSubmodule : v (3 : K) ≤ 1 := by simpa using valuationLeOne_22 hvImpl 3
      have hx1 : v x ≤ v x ^ 2 := by nlinarith
      have hy2 : v y ≤ v x ^ 2 := by nlinarith
      refine subLeC_3 hvImpl (addLeC_3 hvImpl (addLeC_3 hvImpl ?_ ?_) (h4.trans (by nlinarith)))
        (mulLeA_2 h1 hy2)
      · exact mulLeA_2 toNNRealSubmodule (by rw [map_pow])
      · rw [mul_assoc]; exact mulLeA_2 n2Impl (mulLeA_2 h2 hx1)
    rw [e, map_div₀, hValuationLtOne_3]
    calc _ ≤ v x ^ 2 / v y ^ 2 := div_le_div_of_nonneg_right hn hPowIdentity_447.le
      _ = v (x / y) ^ 2 := by rw [map_div₀, div_pow]
      _ ≤ r ^ 2 := pow_le_pow_left₀ (v.nonneg _) hr₁ 2
  · have e : (y - ℓ * x)⁻¹ = (2 * y + W.a₁ * x + W.a₃) / (-y ^ 2 + R) := by
      rw [← hQ, eq_div_iff (mul_ne_zero realInProof_32 hd0Impl)]; field_simp
    have hRangeNotMem : v (2 * y + W.a₁ * x + W.a₃) ≤ v y := by
      have n2Impl : v (2 : K) ≤ 1 := by simpa using valuationLeOne_22 hvImpl 2
      exact addLeC_3 hvImpl (addLeC_3 hvImpl (mulLeA_2 n2Impl le_rfl) (mulLeA_2 h1 hxy.le))
        (h3.trans hvy.le)
    rw [e, map_div₀, hValuationLtOne_3]
    calc _ ≤ v y / v y ^ 2 := div_le_div_of_nonneg_right hRangeNotMem hPowIdentity_447.le
      _ = v y⁻¹ := by rw [map_inv₀]; field_simp
      _ ≤ r ^ 3 := hw ▸ pow_le_pow_left₀ (v.nonneg _) hr₁ 3

private lemma analyticAtEqEval (hvImpl : IsNonarchimedean v) (hW : Integral v W) {x₁ x₂ x₃ y₁ y₂ ℓ : K} {r : ℝ}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hr₁ : v (x₁ / y₁) ≤ r) (hr₂ : v (x₂ / y₂) ≤ r) (hr : r < 1)
    (hν : y₁ - ℓ * x₁ ≠ 0) (hl : v (ℓ / (y₁ - ℓ * x₁)) ≤ r ^ 2) (hm : v (y₁ - ℓ * x₁)⁻¹ ≤ r ^ 3)
    (hAddIdentity_301 : y₂ = ℓ * x₂ + (y₁ - ℓ * x₁)) (hc₁ : x₃ = ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x₁ - x₂)
    (hc₂ : 2 * x₁ * ℓ ^ 2 + (W.a₁ * x₁ - 2 * y₁ - W.a₃) * ℓ + (-W.a₁ * y₁ + W.a₄) =
      x₁ * x₂ + x₁ * x₃ + x₂ * x₃)
    (hc₃ : -x₁ ^ 2 * ℓ ^ 2 + (2 * x₁ * y₁ + W.a₃ * x₁) * ℓ - (y₁ ^ 2 + W.a₃ * y₁ - W.a₆) =
      -(x₁ * x₂ * x₃))
    (h₃ : W.toAffine.Equation x₃ (ℓ * (x₃ - x₁) + y₁)) :
    1 < v x₃ ∧ v (x₃ / (ℓ * (x₃ - x₁) + y₁)) ≤ r ∧
      v (x₁ / y₁ + x₂ / y₂ + x₃ / (ℓ * (x₃ - x₁) + y₁)) ≤ r ^ 2 := by
  have hr0 : 0 ≤ r := (v.nonneg _).trans hr₁
  obtain ⟨h1, h2, h3, h4, h6Impl⟩ := hW
  have r2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr.le
  have r32 := powBoundInProof_1758 hr0 hr (by norm_num : 2 ≤ 3)
  have hSDvdSub := powBoundInProof_1758 hr0 hr (by norm_num : 1 ≤ 2)
  rw [pow_one] at hSDvdSub
  obtain ⟨ν, hSqrtIdentity_5⟩ : ∃ ν, ν = y₁ - ℓ * x₁ := ⟨_, rfl⟩
  rw [← hSqrtIdentity_5] at hν hl hm hAddIdentity_301
  have hAddIdentity_219 : y₁ = ℓ * x₁ + ν := by rw [hSqrtIdentity_5]; ring
  obtain ⟨y₃, hNegY_3⟩ : ∃ y₃, y₃ = ℓ * (x₃ - x₁) + y₁ := ⟨_, rfl⟩
  rw [← hNegY_3] at h₃ ⊢
  have hAddIdentity_345 : y₃ = ℓ * x₃ + ν := by rw [hNegY_3, hAddIdentity_219]; ring
  subst hAddIdentity_301
  rw [hAddIdentity_219] at hc₂ hc₃
  have hP : y₁ * (ℓ * x₂ + ν) * y₃ = ν ^ 3 - W.a₂ * ℓ * ν ^ 2 + W.a₄ * ℓ ^ 2 * ν - W.a₆ * ℓ ^ 3 := by
    rw [hAddIdentity_219, hAddIdentity_345]
    linear_combination ℓ ^ 3 * hc₃ - ℓ ^ 2 * ν * hc₂ + ℓ * ν ^ 2 * hc₁
  have hN : x₁ * (ℓ * x₂ + ν) * y₃ + x₂ * y₁ * y₃ + x₃ * y₁ * (ℓ * x₂ + ν) =
      -(W.a₁ * ℓ * ν ^ 2) - W.a₂ * ν ^ 2 + W.a₃ * ℓ ^ 2 * ν + 2 * W.a₄ * ℓ * ν - 3 * W.a₆ * ℓ ^ 2 := by
    rw [hAddIdentity_219, hAddIdentity_345]
    linear_combination 3 * ℓ ^ 2 * hc₃ - 2 * ℓ * ν * hc₂ + ν ^ 2 * hc₁
  obtain ⟨α, hMvPolynomialIdentity_22⟩ : ∃ c, c = ℓ / ν := ⟨_, rfl⟩
  obtain ⟨β, hSqrtBound_3⟩ : ∃ c, c = ν⁻¹ := ⟨_, rfl⟩
  rw [← hMvPolynomialIdentity_22] at hl
  rw [← hSqrtBound_3] at hm
  have hPowEqMulBound : v (α * β) ≤ r ^ 2 := (mulBoundInProof_120 hl hm (by positivity)).trans
    (mul_le_of_le_one_right (by positivity) ((powBoundInProof_1758 hr0 hr (by norm_num : 0 ≤ 3)).trans
      (by norm_num)))
  have hlk : ∀ k, k ≠ 0 → v (α ^ k) ≤ r ^ 2 := fun k hk => by
    rw [map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) hl k).trans (pow_le_of_le_one (by positivity) r2 hk)
  set c₃ := 1 - W.a₂ * α + W.a₄ * α ^ 2 - W.a₆ * α ^ 3 with negYInProof_4
  set c₂ := -(W.a₁ * α) - W.a₂ * β + W.a₃ * α ^ 2 + 2 * (W.a₄ * (α * β)) -
    3 * (W.a₆ * (α ^ 2 * β)) with hLeMaxRightIdentity_12
  have hPc : y₁ * (ℓ * x₂ + ν) * y₃ = ν ^ 3 * c₃ := by
    rw [hP, negYInProof_4, hMvPolynomialIdentity_22]; field_simp
  have hNBound_5 : x₁ * (ℓ * x₂ + ν) * y₃ + x₂ * y₁ * y₃ + x₃ * y₁ * (ℓ * x₂ + ν) = ν ^ 3 * c₂ := by
    rw [hN, hLeMaxRightIdentity_12, hMvPolynomialIdentity_22, hSqrtBound_3]; field_simp
  have hNegY : v c₃ = 1 := by
    have : v (c₃ - 1) ≤ r ^ 2 := by
      rw [show c₃ - 1 = -(W.a₂ * α) + W.a₄ * α ^ 2 - W.a₆ * α ^ 3 by rw [negYInProof_4]; ring]
      refine subLeC_3 hvImpl (addLeC_3 hvImpl ?_ (mulLeA_2 h4 (hlk 2 (by norm_num))))
        (mulLeA_2 h6Impl (hlk 3 (by norm_num)))
      rw [v.map_neg]; exact mulLeA_2 h2 hl
    rw [show c₃ = 1 + (c₃ - 1) by ring, addIdentity_268 hvImpl (by rw [map_one]; linarith), map_one]
  have hMapZeroDistinct_19 : c₃ ≠ 0 := fun h0 => by rw [h0, map_zero] at hNegY; exact zero_ne_one hNegY
  have hPowEqBy_692 : v c₂ ≤ r ^ 2 := by
    have n2Impl : v (2 : K) ≤ 1 := by simpa using valuationLeOne_22 hvImpl 2
    have toNNRealSubmodule : v (3 : K) ≤ 1 := by simpa using valuationLeOne_22 hvImpl 3
    refine subLeC_3 hvImpl (addLeC_3 hvImpl (addLeC_3 hvImpl (subLeC_3 hvImpl ?_ (mulLeA_2 h2
      (hm.trans r32))) (mulLeA_2 h3 (hlk 2 (by norm_num)))) (mulLeA_2 n2Impl
      (mulLeA_2 h4 hPowEqMulBound))) (mulLeA_2 toNNRealSubmodule (mulLeA_2 h6Impl ?_))
    · rw [v.map_neg]; exact mulLeA_2 h1 hl
    · rw [sq, mul_assoc]
      exact (mulBoundInProof_120 hl hPowEqMulBound (by positivity)).trans
        (by nlinarith [pow_nonneg hr0 2])
  have onePoint_35 : ν ^ 3 ≠ 0 := pow_ne_zero 3 hν
  have hOneStrictBound_7 : y₃ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPc; exact mul_ne_zero onePoint_35 hMapZeroDistinct_19 hPc.symm
  have hy₂ : ℓ * x₂ + ν ≠ 0 := hy₂
  have hS : (x₁ / y₁ + x₂ / (ℓ * x₂ + ν) + x₃ / y₃) * c₃ = c₂ := by
    have e : (x₁ / y₁ + x₂ / (ℓ * x₂ + ν) + x₃ / y₃) * (y₁ * (ℓ * x₂ + ν) * y₃) =
        x₁ * (ℓ * x₂ + ν) * y₃ + x₂ * y₁ * y₃ + x₃ * y₁ * (ℓ * x₂ + ν) := by
      rw [div_add_div _ _ hy₁ hy₂, div_add_div _ _ (mul_ne_zero hy₁ hy₂) hOneStrictBound_7,
        div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hy₁ hy₂) hOneStrictBound_7)]
      ring
    rw [hPc, hNBound_5] at e
    exact mul_left_cancel₀ onePoint_35 (by linear_combination e)
  have hvSImpl : v (x₁ / y₁ + x₂ / (ℓ * x₂ + ν) + x₃ / y₃) ≤ r ^ 2 := by
    have e := congrArg v hS
    rw [map_mul, hNegY, mul_one] at e
    rw [e]; exact hPowEqBy_692
  have hAlgebraMapIdentity_36 : v (x₃ / y₃) ≤ r := by
    rw [show x₃ / y₃ = (x₁ / y₁ + x₂ / (ℓ * x₂ + ν) + x₃ / y₃) - x₁ / y₁ - x₂ / (ℓ * x₂ + ν) by ring]
    exact subLeC_3 hvImpl (subLeC_3 hvImpl (hvSImpl.trans hSDvdSub) hr₁) hr₂
  have hw₃ : y₃⁻¹ = β - α * (x₃ / y₃) := by
    rw [hSqrtBound_3, hMvPolynomialIdentity_22]; field_simp; linear_combination -hAddIdentity_345
  have hByIdentity_396 : 1 < v y₃ := by
    have : v y₃⁻¹ ≤ r ^ 3 := by
      rw [hw₃]
      refine subLeC_3 hvImpl hm ?_
      rw [map_mul]
      calc v α * v (x₃ / y₃) ≤ r ^ 2 * r := mul_le_mul hl hAlgebraMapIdentity_36 (v.nonneg _) (by positivity)
        _ = r ^ 3 := by ring
    rw [map_inv₀] at this
    have hpos : 0 < v y₃ := v.pos hOneStrictBound_7
    exact (inv_lt_one₀ hpos).mp (this.trans_lt (pow_lt_one₀ hr0 hr (by norm_num)))
  refine ⟨?_, hAlgebraMapIdentity_36, hvSImpl⟩
  by_contra hle
  push Not at hle
  rw [Affine.equation_iff] at h₃
  have hR : v (x₃ ^ 3 + W.a₂ * x₃ ^ 2 + W.a₄ * x₃ + W.a₆) ≤ 1 := by
    have hx0 := v.nonneg x₃
    refine addLeC_3 hvImpl (addLeC_3 hvImpl (addLeC_3 hvImpl ?_ ?_) ?_) h6Impl
    · rw [map_pow]; exact pow_le_one₀ hx0 hle
    · exact mulLeA_2 h2 (by rw [map_pow]; exact pow_le_one₀ hx0 hle)
    · exact mulLeA_2 h4 hle
  have hL : v (y₃ ^ 2 + W.a₁ * x₃ * y₃ + W.a₃ * y₃) = v y₃ ^ 2 := by
    rw [show y₃ ^ 2 + W.a₁ * x₃ * y₃ + W.a₃ * y₃ = y₃ ^ 2 + (W.a₁ * x₃ * y₃ + W.a₃ * y₃) by ring,
      addIdentity_268 hvImpl, map_pow]
    rw [map_pow]
    refine lt_of_le_of_lt (addLeC_3 hvImpl (c := v y₃) ?_ (mulLeA_2 h3 le_rfl)) (by nlinarith)
    rw [map_mul, map_mul]
    have hax : v W.a₁ * v x₃ ≤ 1 := by nlinarith [v.nonneg W.a₁, v.nonneg x₃]
    nlinarith [v.nonneg W.a₁, v.nonneg x₃, v.nonneg y₃]
  rw [h₃] at hL
  nlinarith

private def toAffinePoint_43 : W.toAffine.Point → K
  | .zero => 0
  | .some x y _ => x / y

private def toAffinePoint_2 (v : AbsoluteValue K ℝ) : W.toAffine.Point → Prop
  | .zero => True
  | .some x _ _ => 1 < v x

private lemma toAffineEqZero_10 : toAffinePoint_43 (0 : W.toAffine.Point) = 0 := rfl

private lemma addLePow_126 (hvImpl : IsNonarchimedean v) (hW : Integral v W) {r : ℝ} (hr : r < 1)
    {P Q : W.toAffine.Point} (hP : toAffinePoint_2 v P) (hQ : toAffinePoint_2 v Q) (primeInProof_32 : v (toAffinePoint_43 P) ≤ r)
    (negYInProof : v (toAffinePoint_43 Q) ≤ r) : toAffinePoint_2 v (P + Q) ∧ v (toAffinePoint_43 (P + Q) - toAffinePoint_43 P - toAffinePoint_43 Q) ≤ r ^ 2 := by
  have hr0 : 0 ≤ r := (v.nonneg _).trans primeInProof_32
  have hr2Impl : 0 ≤ r ^ 2 := by positivity
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rw [← Affine.Point.zero_def, zero_add, toAffineEqZero_10, sub_zero, sub_self, map_zero]
    exact ⟨hQ, hr2Impl⟩
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rw [← Affine.Point.zero_def, add_zero, toAffineEqZero_10, sub_zero, sub_self, map_zero]
    exact ⟨hP, hr2Impl⟩
  have hx₁ : 1 < v x₁ := hP
  have hx₂ : 1 < v x₂ := hQ
  have hr₁ : v (x₁ / y₁) ≤ r := primeInProof_32
  have hr₂ : v (x₂ / y₂) ≤ r := negYInProof
  change toAffinePoint_2 v _ ∧ v (toAffinePoint_43 _ - x₁ / y₁ - x₂ / y₂) ≤ r ^ 2
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2, toAffineEqZero_10]
    refine ⟨trivial, ?_⟩
    obtain ⟨rfl, rfl⟩ := hxy
    rw [show (0 : K) - x₁ / W.toAffine.negY x₁ y₂ - x₁ / y₂ =
      -(x₁ / y₂ + x₁ / W.toAffine.negY x₁ y₂) by ring, v.map_neg]
    exact (toAffineLePow hvImpl hW h₂.1 hx₂).trans (pow_le_pow_left₀ (v.nonneg _) hr₂ 2)
  rw [Affine.Point.add_some hxy]
  obtain ⟨hy₁, -, -, -, -, -⟩ := sqrtBound hvImpl hW h₁.1 hx₁
  obtain ⟨hy₂, -, -, -, -, -⟩ := sqrtBound hvImpl hW h₂.1 hx₂
  have hc := Affine.addPolynomial_slope h₁.1 h₂.1 hxy
  have h₃ := Affine.equation_negAdd h₁.1 h₂.1 hxy
  obtain ⟨ℓ, hHasDerivAtIdentity⟩ : ∃ ℓ, W.toAffine.slope x₁ x₂ y₁ y₂ = ℓ := ⟨_, rfl⟩
  rw [hHasDerivAtIdentity] at hc h₃
  rw [Affine.addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hc
  obtain ⟨-, -, hc₂, hc₃⟩ := Cubic.mk.inj hc
  have key : y₁ - ℓ * x₁ ≠ 0 ∧ v (ℓ / (y₁ - ℓ * x₁)) ≤ r ^ 2 ∧ v (y₁ - ℓ * x₁)⁻¹ ≤ r ^ 3 ∧
      y₂ = ℓ * x₂ + (y₁ - ℓ * x₁) := by
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have hyyImpl := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
      subst hx hyyImpl
      rw [Affine.slope_of_Y_ne rfl hy] at hHasDerivAtIdentity
      have hℓ : ℓ * (y₁ - W.toAffine.negY x₁ y₁) =
          3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := by
        rw [← hHasDerivAtIdentity, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
      obtain ⟨a, b, c⟩ := tangentImpl hvImpl hW h₁.1 hx₁ hr₁ hy hℓ
      exact ⟨a, b, c, by ring⟩
    · rw [Affine.slope_of_X_ne hx] at hHasDerivAtIdentity
      have hℓ : ℓ * (x₁ - x₂) = y₁ - y₂ := by rw [← hHasDerivAtIdentity, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
      obtain ⟨a, b, c⟩ := mulNePow hvImpl hW h₁.1 h₂.1 hx₁ hx₂ hr₁ hr₂ hr hx hℓ
      exact ⟨a, b, c, by linear_combination hℓ⟩
  obtain ⟨hν, hl, hm, hAddIdentity_301⟩ := key
  obtain ⟨hx₃, hAlgebraMapIdentity_36, hS⟩ := analyticAtEqEval hvImpl hW hy₁ hy₂ hr₁ hr₂ hr hν hl hm hAddIdentity_301 rfl hc₂ hc₃ h₃
  refine ⟨show 1 < v (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)) by rw [hHasDerivAtIdentity]; exact hx₃, ?_⟩
  change v (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) /
    W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁ / y₁ - x₂ / y₂) ≤ r ^ 2
  rw [hHasDerivAtIdentity, Affine.addY]
  have hn := toAffineLePow hvImpl hW h₃ hx₃
  rw [show W.toAffine.addX x₁ x₂ ℓ / W.toAffine.negY (W.toAffine.addX x₁ x₂ ℓ)
      (W.toAffine.negAddY x₁ x₂ y₁ ℓ) - x₁ / y₁ - x₂ / y₂ =
    (W.toAffine.addX x₁ x₂ ℓ / W.toAffine.negAddY x₁ x₂ y₁ ℓ + W.toAffine.addX x₁ x₂ ℓ /
      W.toAffine.negY (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.negAddY x₁ x₂ y₁ ℓ)) -
    (x₁ / y₁ + x₂ / y₂ + W.toAffine.addX x₁ x₂ ℓ / W.toAffine.negAddY x₁ x₂ y₁ ℓ) by ring]
  exact subLeC_3 hvImpl (hn.trans (pow_le_pow_left₀ (v.nonneg _) hAlgebraMapIdentity_36 2)) hS

private lemma affineLePow (hvImpl : IsNonarchimedean v) (hW : Integral v W) {x y : K}
    (h : W.toAffine.Nonsingular x y) (hx : 1 < v x) (k : ℕ) :
    toAffinePoint_2 v (k • Affine.Point.some x y h) ∧
      v (toAffinePoint_43 (k • Affine.Point.some x y h) - k * (x / y)) ≤ v (x / y) ^ 2 := by
  obtain ⟨-, -, -, -, ht0Impl, ht⟩ := sqrtBound hvImpl hW h.1 hx
  have ht2Impl : v (x / y) ^ 2 ≤ v (x / y) := by nlinarith
  induction k with
  | zero =>
    rw [zero_smul, toAffineEqZero_10, Nat.cast_zero, zero_mul, sub_zero, map_zero]
    exact ⟨trivial, by positivity⟩
  | succ k ih =>
    rw [succ_nsmul]
    have hk : v (toAffinePoint_43 (k • Affine.Point.some x y h)) ≤ v (x / y) := by
      rw [show toAffinePoint_43 (k • Affine.Point.some x y h) =
        (toAffinePoint_43 (k • Affine.Point.some x y h) - k * (x / y)) + k * (x / y) by ring]
      exact addLeC_3 hvImpl (ih.2.trans ht2Impl) (mulLeA_2 (valuationLeOne_22 hvImpl k) le_rfl)
    obtain ⟨hL, hb⟩ := addLePow_126 hvImpl hW ht ih.1 (show toAffinePoint_2 v (Affine.Point.some x y h) from hx) hk
      (le_refl (v (x / y)))
    refine ⟨hL, ?_⟩
    have e : toAffinePoint_43 (k • Affine.Point.some x y h + Affine.Point.some x y h) - ((k + 1 : ℕ) : K) * (x / y) =
        (toAffinePoint_43 (k • Affine.Point.some x y h + Affine.Point.some x y h) -
          toAffinePoint_43 (k • Affine.Point.some x y h) - toAffinePoint_43 (Affine.Point.some x y h)) +
        (toAffinePoint_43 (k • Affine.Point.some x y h) - k * (x / y)) := by
      change _ = _ - _ - x / y + _
      push_cast; ring
    rw [e]
    exact addLeC_3 hvImpl hb ih.2

theorem integralMapMul : AbsoluteValueWeierstrassCurve_2 := by
  intro K _ v W m x y h hvImpl h1 h2 h3 h4 h6Impl hm
  have hW : Integral v W := ⟨h1, h2, h3, h4, h6Impl⟩
  have algebraMapInProof_147 : v (m : K) ≤ 1 := valuationLeOne_22 hvImpl m
  have hm0 := v.nonneg (m : K)
  rw [map_mul, map_pow]
  rcases le_or_gt (v x) 1 with hx | hx
  · have : v (m : K) ^ 2 ≤ 1 := pow_le_one₀ hm0 algebraMapInProof_147
    nlinarith [v.nonneg x]
  · obtain ⟨-, -, hsq, -, ht0Impl, -⟩ := sqrtBound hvImpl hW h.1 hx
    have hb := (affineLePow hvImpl hW h hx m).2
    rw [hm, toAffineEqZero_10, zero_sub, v.map_neg, map_mul] at hb
    have hmt : v (m : K) ≤ v (x / y) := by
      by_contra hlt; push Not at hlt; nlinarith
    calc v (m : K) ^ 2 * v x ≤ v (x / y) ^ 2 * v x := by gcongr
      _ = 1 := hsq

end Corollaries.EllipticTranscendence
