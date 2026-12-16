module
public import P.SzpiroConjecture.CanonicalHeightBounds.PrimeConditionCondition

public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WithZero

section Values

variable {K : Type} [Field K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}

private structure ValuationNeZeroLtOneToAffineData (v : Valuation K ℤᵐ⁰) (γ : ℤᵐ⁰) : Prop where
  ne_zero : γ ≠ 0
  lt_one : γ < 1
  step : ∀ (z : K) (k : ℕ), v z < γ ^ k → v z ≤ γ ^ (k + 1)

private lemma ValuationNeZeroLtOneToAffineData.lamBound_7 (hγ : ValuationNeZeroLtOneToAffineData v γ) {i j : ℕ} (hij : i < j) : γ ^ j < γ ^ i :=
  pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hγ.ne_zero) hγ.lt_one hij

private lemma ValuationNeZeroLtOneToAffineData.mono (hγ : ValuationNeZeroLtOneToAffineData v γ) {a : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hij : j ≤ i) : v a ≤ γ ^ j := by
  rcases hij.eq_or_lt with rfl | h
  · exact ha
  · exact ha.trans (hγ.lamBound_7 h).le

private lemma boundIdentity_2 {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i) (hb : v b ≤ γ ^ j) :
    v (a * b) ≤ γ ^ (i + j) := by
  rw [map_mul, pow_add]
  exact mul_le_mul' ha hb

private lemma boundIdentity {a : K} {i : ℕ} (ha : v a ≤ γ ^ i) (n : ℕ) :
    v (a ^ n) ≤ γ ^ (i * n) := by
  rw [map_pow, pow_mul]
  exact pow_le_pow_left₀ zero_le ha n

private lemma mulLePow_71 {a c : K} {i : ℕ} (hc : v c ≤ 1) (ha : v a ≤ γ ^ i) :
    v (c * a) ≤ γ ^ i := by
  rw [map_mul]
  calc v c * v a ≤ 1 * γ ^ i := mul_le_mul' hc ha
    _ = γ ^ i := one_mul _

private lemma ValuationNeZeroLtOneToAffineData.add (hγ : ValuationNeZeroLtOneToAffineData v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a + b) ≤ γ ^ min i j :=
  v.map_add_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma ValuationNeZeroLtOneToAffineData.intermediateFieldGt (hγ : ValuationNeZeroLtOneToAffineData v γ) {a b : K} {i j : ℕ} (ha : v a ≤ γ ^ i)
    (hb : v b ≤ γ ^ j) : v (a - b) ≤ γ ^ min i j :=
  v.map_sub_le (hγ.mono ha (min_le_left _ _)) (hγ.mono hb (min_le_right _ _))

private lemma ValuationNeZeroLtOneToAffineData.pNeNatDegree (hγ : ValuationNeZeroLtOneToAffineData v γ) {a : K} {n m k : ℕ} (ha : v (a ^ n) ≤ γ ^ m)
    (hm : n * k < m) : v a ≤ γ ^ (k + 1) := by
  apply hγ.step
  by_contra h
  push Not at h
  have h1 : (γ ^ k) ^ n ≤ v a ^ n := pow_le_pow_left₀ zero_le h n
  rw [← pow_mul, ← map_pow, mul_comm] at h1
  exact absurd (h1.trans ha) (not_le.mpr (hγ.lamBound_7 hm))

private lemma powBoundInProof_547 (hv2Impl : v 2 = 1) {y y' : K} {k : ℕ} (h₁ : v (y' + y) ≤ γ ^ k)
    (h₂ : v (y' - y) ≤ γ ^ k) : v y ≤ γ ^ k := by
  have h := v.map_sub_le h₁ h₂
  rwa [show y' + y - (y' - y) = 2 * y by ring, map_mul, hv2Impl, one_mul] at h

private lemma nLtWithZero (v : Valuation K ℤᵐ⁰) {z₀ : K} (hz₀ : z₀ ≠ 0) (hvImpl : v z₀ < 1) :
    ∃ n : ℤ, n < 0 ∧ ValuationNeZeroLtOneToAffineData v (WithZero.exp n) := by
  have hNeInProof : v z₀ ≠ 0 := (Valuation.ne_zero_iff v).mpr hz₀
  have differentiableOnEqExp : WithZero.log (v z₀) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log hNeInProof, WithZero.exp_zero]
    exact hvImpl
  obtain ⟨n, ⟨π, hValueNeZero, hπ, hn⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n : ℤ => ∃ z : K, z ≠ 0 ∧ v z = WithZero.exp n ∧ n < 0)
    ⟨0, fun _ ⟨_, _, _, h⟩ => h.le⟩
    ⟨WithZero.log (v z₀), z₀, hz₀, (WithZero.exp_log hNeInProof).symm, differentiableOnEqExp⟩
  refine ⟨n, hn, WithZero.exp_ne_zero, ?_, ?_⟩
  · rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr hn
  intro z k hz
  by_cases hz0Impl : z = 0
  · simp [hz0Impl]
  set w := z / π ^ k with hw
  have hw0 : w ≠ 0 := div_ne_zero hz0Impl (pow_ne_zero _ hValueNeZero)
  have hvw : v w = WithZero.exp (WithZero.log (v w)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff v).mpr hw0)).symm
  have hValuationEqOne_3 : v z = WithZero.exp (WithZero.log (v w) + k • n) := by
    rw [show z = w * π ^ k by rw [hw, div_mul_cancel₀ _ (pow_ne_zero _ hValueNeZero)], map_mul, map_pow,
      hvw, hπ]
    simp
  rw [hValuationEqOne_3, ← WithZero.exp_nsmul] at hz
  rw [hValuationEqOne_3, ← WithZero.exp_nsmul]
  have hm : WithZero.log (v w) < 0 := by
    have := WithZero.exp_lt_exp.mp hz
    omega
  have := hmax _ ⟨w, hw0, hvw, hm⟩
  apply WithZero.exp_le_exp.mpr
  rw [add_smul, one_smul]
  linarith

end Values

section MvPolynomialPolynomialConstBallData

variable {K : Type} [Field K] {A B : K}

private lemma weierstrassCurveIdentity_4 (x y : K) : (weierstrassCurve_6 A B).toAffine.negY x y = -y := by
  simp [weierstrassCurve_6]

private lemma mulEqPow_30 [DecidableEq K] {x₁ y₁ x₂ y₂ x₃ y₃ : K}
    {h₁ : (weierstrassCurve_6 A B).toAffine.Nonsingular x₁ y₁}
    {h₂ : (weierstrassCurve_6 A B).toAffine.Nonsingular x₂ y₂}
    {h₃ : (weierstrassCurve_6 A B).toAffine.Nonsingular x₃ y₃}
    (h : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ + Point.some x₃ y₃ h₃ = 0) :
    ∃ ℓ : K, x₁ + x₂ + x₃ = ℓ ^ 2 ∧ y₂ - y₁ = ℓ * (x₂ - x₁) ∧ y₃ - y₁ = ℓ * (x₃ - x₁) ∧
      (x₁ = x₂ → y₁ = y₂ → 2 * ℓ * y₁ = 3 * x₁ ^ 2 + A) := by
  have e₃ := eq_neg_of_add_eq_zero_right h
  by_cases hxy : x₁ = x₂ ∧ y₁ = (weierstrassCurve_6 A B).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, neg_zero] at e₃
    exact absurd e₃ (by simp)
  rw [Point.add_some hxy, Point.neg_some, Point.some.injEq] at e₃
  obtain ⟨rfl, rfl⟩ := e₃
  refine ⟨(weierstrassCurve_6 A B).toAffine.slope x₁ x₂ y₁ y₂, ?_, ?_, ?_, ?_⟩
  · simp [weierstrassCurve_6]
  · by_cases hx : x₁ = x₂
    · have hy := Y_eq_of_Y_ne h₁.1 h₂.1 hx (fun h => hxy ⟨hx, h⟩)
      subst hx hy
      ring
    · rw [slope_of_X_ne hx]
      field_simp [sub_ne_zero.mpr hx]
      ring
  · simp [Affine.addY, weierstrassCurve_6]
  · intro hx hy
    subst hx hy
    have hNeInProof : y₁ ≠ (weierstrassCurve_6 A B).toAffine.negY x₁ y₁ := fun h => hxy ⟨rfl, h⟩
    rw [slope_of_Y_ne rfl hNeInProof]
    have h2 : y₁ - (weierstrassCurve_6 A B).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hNeInProof
    rw [weierstrassCurveIdentity_4] at h2 ⊢
    have hy0 : y₁ ≠ 0 := fun h0 => h2 (by rw [h0]; ring)
    have htwo : (2 : K) ≠ 0 := fun h0 => h2 (by rw [sub_neg_eq_add, ← two_mul, h0, zero_mul])
    simp only [weierstrassCurve_6]
    field_simp
    linear_combination (3 * x₁ ^ 2 + A) * inv_mul_cancel₀ htwo

private lemma weierstrassCurveEqPow [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : ValuationNeZeroLtOneToAffineData v γ) (hOneIdentity_14 : v 3 = 1) (hA : v A < 1) {P : (weierstrassCurve_6 A B).toAffine.Point}
    (hP : weierstrassCurveToAffine v P) :
    ∃ x y : K, ∃ h : (weierstrassCurve_6 A B).toAffine.Nonsingular x y, P = .some x y h ∧
      v x ≤ γ ^ 1 ∧ v y ≤ γ ^ 1 ∧ y ^ 2 = x ^ 3 + A * x + B := by
  rcases P with _ | ⟨x, y, h⟩
  · exact hP.elim
  obtain ⟨-, hy, hb⟩ := hP
  have hValuationEqBy_5 : v (3 * x ^ 2) < 1 := by
    have := Valuation.map_sub v (3 * x ^ 2 + A) A
    rw [add_sub_cancel_right] at this
    exact this.trans_lt (max_lt hb hA)
  have hx : v x < 1 := by
    rw [map_mul, hOneIdentity_14, one_mul, map_pow] at hValuationEqBy_5
    by_contra hx
    exact absurd hValuationEqBy_5 (not_lt.mpr (one_le_pow₀ (not_lt.mp hx)))
  refine ⟨x, y, h, rfl, hγ.step x 0 (by simpa using hx), hγ.step y 0 (by simpa using hy), ?_⟩
  have he := (equation_iff x y).mp h.1
  simp only [weierstrassCurve_6] at he
  linear_combination he

private lemma abelInProof [DecidableEq K] {v : Valuation K ℤᵐ⁰} {γ : ℤᵐ⁰}
    (hγ : ValuationNeZeroLtOneToAffineData v γ) (hv2Impl : v 2 = 1) (hOneIdentity_14 : v 3 = 1) (hA : v A < 1)
    (hred : ¬ (v A ≤ γ ^ 4 ∧ v B ≤ γ ^ 6)) (P : (weierstrassCurve_6 A B).toAffine.Point)
    (h₁ : weierstrassCurveToAffine v P) (h₂ : weierstrassCurveToAffine v (2 • P))
    (h₃ : weierstrassCurveToAffine v (3 • P)) (h₄ : weierstrassCurveToAffine v (4 • P)) : False := by
  obtain ⟨x₁, y₁, n₁, e₁, hx₁, hy₁, c₁⟩ := weierstrassCurveEqPow hγ hOneIdentity_14 hA h₁
  obtain ⟨x₂, y₂, n₂, e₂, hx₂, hy₂, c₂⟩ := weierstrassCurveEqPow hγ hOneIdentity_14 hA h₂
  obtain ⟨x₃, y₃, n₃, e₃, hx₃, -, -⟩ := weierstrassCurveEqPow hγ hOneIdentity_14 hA h₃
  obtain ⟨x₄, y₄, n₄, e₄, hSubalgebraEqLeTrans_4, -, -⟩ := weierstrassCurveEqPow hγ hOneIdentity_14 hA h₄
  have k₁ : P + P + -(2 • P) = 0 := by abel
  have k₂ : P + 2 • P + -(3 • P) = 0 := by abel
  have k₃ : 2 • P + 2 • P + -(4 • P) = 0 := by abel
  rw [e₂, e₁, Point.neg_some] at k₁
  rw [e₃, e₂, e₁, Point.neg_some] at k₂
  rw [e₄, e₂, Point.neg_some] at k₃
  obtain ⟨embInProof_3, s₁, -, l₁, t₁⟩ := mulEqPow_30 k₁
  obtain ⟨derivInProof_5, s₂, l₂, -, -⟩ := mulEqPow_30 k₂
  obtain ⟨hToAffine_3, s₃, -, -, t₃⟩ := mulEqPow_30 k₃
  rw [weierstrassCurveIdentity_4] at l₁
  have t₁' := t₁ rfl rfl
  have hDistBoundIdentity_2 := t₃ rfl rfl
  have hℓ₁ : v embInProof_3 ≤ γ ^ 1 := hγ.pNeNatDegree (n := 2) (m := 1) (k := 0)
    (by rw [← s₁]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₁) hx₂) (by norm_num)) (by norm_num)
  have hℓ₂ : v derivInProof_5 ≤ γ ^ 1 := hγ.pNeNatDegree (n := 2) (m := 1) (k := 0)
    (by rw [← s₂]; exact hγ.mono (hγ.add (hγ.add hx₁ hx₂) hx₃) (by norm_num)) (by norm_num)
  have hPowIdentity_399 : v hToAffine_3 ≤ γ ^ 1 := hγ.pNeNatDegree (n := 2) (m := 1) (k := 0)
    (by rw [← s₃]; exact hγ.mono (hγ.add (hγ.add hx₂ hx₂) hSubalgebraEqLeTrans_4) (by norm_num)) (by norm_num)
  have eA : A = 2 * embInProof_3 * y₁ - 3 * x₁ ^ 2 := by linear_combination -t₁'
  have eB : B = y₁ ^ 2 - x₁ ^ 3 - A * x₁ := by linear_combination -c₁
  have eSImpl : y₂ + y₁ = -(embInProof_3 * (x₂ - x₁)) := by linear_combination -l₁
  have hA2 : v A ≤ γ ^ 2 := by
    rw [eA]
    exact hγ.mono (hγ.intermediateFieldGt (boundIdentity_2 (mulLePow_71 hv2Impl.le hℓ₁) hy₁)
      (mulLePow_71 hOneIdentity_14.le (boundIdentity hx₁ 2))) (by norm_num)
  have hB2 : v B ≤ γ ^ 2 := by
    rw [eB]
    exact hγ.mono (hγ.intermediateFieldGt (hγ.intermediateFieldGt (boundIdentity hy₁ 2) (boundIdentity hx₁ 3)) (boundIdentity_2 hA2 hx₁))
      (by norm_num)
  have frameInProof_3 : v B ≤ γ ^ 3 := by
    by_contra frameInProof_3
    have hp : v (y₂ + y₁) ≤ γ ^ 2 := by
      rw [eSImpl, Valuation.map_neg]
      exact hγ.mono (boundIdentity_2 hℓ₁ (hγ.intermediateFieldGt hx₂ hx₁)) (by norm_num)
    have hm : v (y₂ - y₁) ≤ γ ^ 2 := by
      rw [l₂]
      exact hγ.mono (boundIdentity_2 hℓ₂ (hγ.intermediateFieldGt hx₂ hx₁)) (by norm_num)
    have hy : v y₁ ≤ γ ^ 2 := powBoundInProof_547 hv2Impl hp hm
    exact frameInProof_3 (by
      rw [eB]
      exact hγ.mono (hγ.intermediateFieldGt (hγ.intermediateFieldGt (boundIdentity hy 2) (boundIdentity hx₁ 3)) (boundIdentity_2 hA2 hx₁))
        (by norm_num))
  have hPowEqBy_245 : v y₁ ≤ γ ^ 2 := by
    refine hγ.pNeNatDegree (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₁]
    exact hγ.mono (hγ.add (hγ.add (boundIdentity hx₁ 3) (boundIdentity_2 hA2 hx₁)) frameInProof_3) (by norm_num)
  have hIsRatEqHy : v y₂ ≤ γ ^ 2 := by
    refine hγ.pNeNatDegree (n := 2) (m := 3) (k := 1) ?_ (by norm_num)
    rw [c₂]
    exact hγ.mono (hγ.add (hγ.add (boundIdentity hx₂ 3) (boundIdentity_2 hA2 hx₂)) frameInProof_3) (by norm_num)
  by_cases hT : v A ≤ γ ^ 3 ∧ v B ≤ γ ^ 4
  · obtain ⟨hA3, frameInProof_8⟩ := hT
    have hWithTopIdentity : v x₁ ≤ γ ^ 2 := by
      refine hγ.pNeNatDegree (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₁ ^ 3 = y₁ ^ 2 - A * x₁ - B by linear_combination -c₁]
      exact hγ.mono (hγ.intermediateFieldGt (hγ.intermediateFieldGt (boundIdentity hPowEqBy_245 2) (boundIdentity_2 hA3 hx₁)) frameInProof_8) (by norm_num)
    have hx₂' : v x₂ ≤ γ ^ 2 := by
      refine hγ.pNeNatDegree (n := 3) (m := 4) (k := 1) ?_ (by norm_num)
      rw [show x₂ ^ 3 = y₂ ^ 2 - A * x₂ - B by linear_combination -c₂]
      exact hγ.mono (hγ.intermediateFieldGt (hγ.intermediateFieldGt (boundIdentity hIsRatEqHy 2) (boundIdentity_2 hA3 hx₂)) frameInProof_8) (by norm_num)
    by_cases hMap_12 : v B ≤ γ ^ 5
    ·
      have hy : v y₁ ≤ γ ^ 3 := by
        refine hγ.pNeNatDegree (n := 2) (m := 5) (k := 2) ?_ (by norm_num)
        rw [c₁]
        exact hγ.mono (hγ.add (hγ.add (boundIdentity hWithTopIdentity 3) (boundIdentity_2 hA3 hWithTopIdentity)) hMap_12) (by norm_num)
      have frameInProof_4 : v A ≤ γ ^ 4 := by
        rw [eA]
        exact hγ.mono (hγ.intermediateFieldGt (boundIdentity_2 (mulLePow_71 hv2Impl.le hℓ₁) hy)
          (mulLePow_71 hOneIdentity_14.le (boundIdentity hWithTopIdentity 2))) (by norm_num)
      refine hred ⟨frameInProof_4, ?_⟩
      rw [eB]
      exact hγ.mono (hγ.intermediateFieldGt (hγ.intermediateFieldGt (boundIdentity hy 2) (boundIdentity hWithTopIdentity 3)) (boundIdentity_2 frameInProof_4 hWithTopIdentity))
        (by norm_num)
    ·
      have hp : v (y₂ + y₁) ≤ γ ^ 3 := by
        rw [eSImpl, Valuation.map_neg]
        exact hγ.mono (boundIdentity_2 hℓ₁ (hγ.intermediateFieldGt hx₂' hWithTopIdentity)) (by norm_num)
      have hm : v (y₂ - y₁) ≤ γ ^ 3 := by
        rw [l₂]
        exact hγ.mono (boundIdentity_2 hℓ₂ (hγ.intermediateFieldGt hx₂' hWithTopIdentity)) (by norm_num)
      have hy : v y₁ ≤ γ ^ 3 := powBoundInProof_547 hv2Impl hp hm
      exact hMap_12 (by
        rw [eB]
        exact hγ.mono (hγ.intermediateFieldGt (hγ.intermediateFieldGt (boundIdentity hy 2) (boundIdentity hWithTopIdentity 3)) (boundIdentity_2 hA3 hWithTopIdentity))
          (by norm_num))
  ·
    apply hT
    have u₁ : v (3 * x₁ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← t₁']
      exact hγ.mono (boundIdentity_2 (mulLePow_71 hv2Impl.le hℓ₁) hPowEqBy_245) (by norm_num)
    have lamSubmodule : v (3 * x₂ ^ 2 + A) ≤ γ ^ 3 := by
      rw [← hDistBoundIdentity_2]
      exact hγ.mono (boundIdentity_2 (mulLePow_71 hv2Impl.le hPowIdentity_399) hIsRatEqHy) (by norm_num)
    have computableGt_16 : x₂ = embInProof_3 ^ 2 - 2 * x₁ := by linear_combination s₁
    have intermediateFieldIndepConditionMap : 3 * (3 * x₁ ^ 2) = (3 * x₂ ^ 2 + A) - (3 * x₁ ^ 2 + A) - 3 * embInProof_3 ^ 4
        + 2 * (2 * (3 * (embInProof_3 ^ 2 * x₁))) := by
      linear_combination (-3 * (x₂ + embInProof_3 ^ 2 - 2 * x₁)) * computableGt_16
    have h9Impl : v (x₁ ^ 2) ≤ γ ^ 3 := by
      have := hγ.add (hγ.intermediateFieldGt (hγ.intermediateFieldGt lamSubmodule u₁) (mulLePow_71 hOneIdentity_14.le (boundIdentity hℓ₁ 4)))
        (mulLePow_71 hv2Impl.le (mulLePow_71 hv2Impl.le (mulLePow_71 hOneIdentity_14.le
          (boundIdentity_2 (boundIdentity hℓ₁ 2) hx₁))))
      rw [← intermediateFieldIndepConditionMap, map_mul, hOneIdentity_14, one_mul, map_mul, hOneIdentity_14, one_mul] at this
      exact hγ.mono this (by norm_num)
    have hWithTopIdentity : v x₁ ≤ γ ^ 2 := hγ.pNeNatDegree (n := 2) (m := 3) (k := 1) h9Impl (by norm_num)
    have hA3 : v A ≤ γ ^ 3 := by
      rw [show A = (3 * x₁ ^ 2 + A) - 3 * x₁ ^ 2 by ring]
      exact hγ.mono (hγ.intermediateFieldGt u₁ (mulLePow_71 hOneIdentity_14.le (boundIdentity hWithTopIdentity 2))) (by norm_num)
    refine ⟨hA3, ?_⟩
    rw [eB]
    exact hγ.mono (hγ.intermediateFieldGt (hγ.intermediateFieldGt (boundIdentity hPowEqBy_245 2) (boundIdentity hWithTopIdentity 3)) (boundIdentity_2 hA3 hWithTopIdentity))
      (by norm_num)

end MvPolynomialPolynomialConstBallData

theorem hzeroWeierstrassCurve : CorollariesCondition_82 := by
  intro hsub K _ _ v A B hv2Impl hOneIdentity_14 hA hB hred P
  have hzeroImpl : ¬ weierstrassCurveToAffine v (0 : (weierstrassCurve_6 A B).toAffine.Point) := fun h => h
  have hneg : ∀ Q : (weierstrassCurve_6 A B).toAffine.Point,
      ¬ weierstrassCurveToAffine v Q → ¬ weierstrassCurveToAffine v (-Q) := fun Q hQ => by
    simpa using hsub K v A B hv2Impl hOneIdentity_14 hA.le hB.le 0 Q hzeroImpl hQ
  have haddImpl : ∀ Q R : (weierstrassCurve_6 A B).toAffine.Point, ¬ weierstrassCurveToAffine v Q →
      ¬ weierstrassCurveToAffine v R → ¬ weierstrassCurveToAffine v (Q + R) := fun Q R hQ hR => by
    simpa using hsub K v A B hv2Impl hOneIdentity_14 hA.le hB.le Q (-R) hQ (hneg R hR)
  have hsmulImpl : ∀ (n : ℕ) (Q : (weierstrassCurve_6 A B).toAffine.Point),
      ¬ weierstrassCurveToAffine v Q → ¬ weierstrassCurveToAffine v (n • Q) := by
    intro n Q hQ
    induction n with
    | zero => simpa using hzeroImpl
    | succ n ih => rw [succ_nsmul]; exact haddImpl _ _ ih hQ
  intro h12
  have key : ∀ k m : ℕ, k * m = 12 → weierstrassCurveToAffine v (k • P) := fun k m injRingHom => by
    by_contra h
    have := hsmulImpl m _ h
    rw [smul_smul, (mul_comm m k).trans injRingHom] at this
    exact this h12
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    exact hred ⟨by simp, by simp⟩
  obtain ⟨z₀, hz₀, hToAffine_4⟩ : ∃ z : K, z ≠ 0 ∧ v z < 1 := by
    rcases hAB with h | h
    · exact ⟨A, h, hA⟩
    · exact ⟨B, h, hB⟩
  obtain ⟨n, hn, hγ⟩ := nLtWithZero v hz₀ hToAffine_4
  have primeCondition_25 : ¬ (v A ≤ WithZero.exp n ^ 4 ∧ v B ≤ WithZero.exp n ^ 6) := by
    rintro ⟨h4, h6Impl⟩
    refine hred ⟨h4.trans ?_, h6Impl.trans ?_⟩
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
    · rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
      omega
  exact abelInProof hγ hv2Impl hOneIdentity_14 hA primeCondition_25 P (by simpa using key 1 12 rfl)
    (key 2 6 rfl) (key 3 4 rfl) (key 4 3 rfl)

end Corollaries
