module
public import P.EffectiveVojtaInequality.SumProductEstimates.LamCondition

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.NegMulLogEqOrLtOfLeTheory
open Finset Real SuppLamTheory

def negMulLogInProof_3 (a b : ℝ) : ℝ := negMulLog a + negMulLog b - negMulLog (a + b)

def LogCondition_28 (ε θ : ℝ) : Prop :=
  0 < θ ∧ θ ≤ 1 / 16 ∧ 3 * logInProof_22 (2 * θ) ≤ ε / 1024 ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
    Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ) ∧ θ / τ + 2 * θ ≤ 1 / 2 ∧
    2 * logInProof_22 (θ / τ + 2 * θ) ≤ ε / 256

private theorem logLeMul_34 {a s q : ℝ} (ha : 0 ≤ a) (hasImpl : a ≤ s) (hq : 0 < q) :
    a * Real.log s + a * Real.log q - a * Real.log a ≤ q * s - a := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    simp only [zero_mul, add_zero, sub_zero, sub_self]
    exact mul_nonneg hq.le hasImpl
  · have hs : 0 < s := lt_of_lt_of_le h hasImpl
    have key : Real.log (q * s / a) ≤ q * s / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) h.ne', Real.log_mul hq.ne' hs.ne'] at key
    have h2 := mul_le_mul_of_nonneg_left key ha
    have e : a * (q * s / a - 1) = q * s - a := by field_simp
    rw [e] at h2
    nlinarith [h2]

private theorem logBound_538 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log a ≤ a * Real.log (a + b) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) ha

private theorem logLeMul_29 {q : ℝ} (hq0Impl : 0 ≤ q) (hq : q ≤ 1 / 2) :
    Real.log (1 / (1 - q)) ≤ 2 * q := by
  have h1 : 0 < 1 - q := by linarith
  have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1)
  have h3 : 1 / (1 - q) - 1 = q / (1 - q) := by field_simp; ring
  have h4 : q / (1 - q) ≤ 2 * q := by rw [div_le_iff₀ h1]; nlinarith
  linarith

theorem logBound_614 {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq0Impl : 0 < q) (hq1Impl : q < 1) :
    negMulLogInProof_3 a b ≤ a * Real.log (1 / q) + b * Real.log (1 / (1 - q)) := by
  have h1 := logLeMul_34 ha (le_add_of_nonneg_right hb) hq0Impl
  have h2 := logLeMul_34 hb (le_add_of_nonneg_left ha) (sub_pos.mpr hq1Impl)
  unfold negMulLogInProof_3
  simp only [Real.negMulLog, one_div, Real.log_inv]
  nlinarith [h1, h2]

theorem valueNonneg_346 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ negMulLogInProof_3 a b := by
  have h1 := logBound_538 ha hb
  have h2 := logBound_538 hb ha
  rw [add_comm b a] at h2
  unfold negMulLogInProof_3
  simp only [Real.negMulLog]
  nlinarith [h1, h2]

private theorem sumLeLog_22 {θ p m : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (C D : ℤ → ℝ)
    (hC0Impl : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (hMaxBound_2 : ∀ k ∈ s, D k ≤ m) (hValuePos_26 : 0 < θ)
    (hθ : θ ≤ 1 / 16) (hp : 0 < p) (hpmImpl : p ≤ m) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p) :
    ∑ k ∈ s, negMulLogInProof_3 (C k) (D k) ≤ 2 * n * (logInProof_22 (2 * θ) * (m * logInProof_22 (p / m))) := by
  have hm : 0 < m := lt_of_lt_of_le hp hpmImpl
  set q := 2 * θ * p / m with hq
  have hq0Impl : 0 < q := by positivity
  have hq1Impl : q ≤ 2 * θ := by rw [hq, div_le_iff₀ hm]; nlinarith
  have logInProof_150 : Real.log (1 / (1 - q)) ≤ 2 * q := logLeMul_29 hq0Impl.le (by linarith)
  have hL : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by rw [le_div_iff₀ hq0Impl]; linarith)
  have step : ∀ k ∈ s, negMulLogInProof_3 (C k) (D k) ≤ C k * Real.log (1 / q) + m * (2 * q) := by
    intro k hk
    have h1 := logBound_614 (hC0Impl k hk) (hD0 k hk) hq0Impl (by linarith)
    have h2 : D k * Real.log (1 / (1 - q)) ≤ m * (2 * q) :=
      (mul_le_mul_of_nonneg_left logInProof_150 (hD0 k hk)).trans
        (mul_le_mul_of_nonneg_right (hMaxBound_2 k hk) (by positivity))
    linarith
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hsum : ∑ k ∈ s, negMulLogInProof_3 (C k) (D k) ≤ (2 * n * θ * p) * Real.log (1 / q) + n * (m * (2 * q)) := by
    calc ∑ k ∈ s, negMulLogInProof_3 (C k) (D k) ≤ ∑ k ∈ s, (C k * Real.log (1 / q) + m * (2 * q)) := sum_le_sum step
      _ = (∑ k ∈ s, C k) * Real.log (1 / q) + n * (m * (2 * q)) := by
          rw [sum_add_distrib, ← sum_mul, sum_const, hs, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hmqImpl : m * (2 * q) = 4 * θ * p := by rw [hq]; field_simp; ring
  have logInProof_152 : Real.log (1 / q) = -Real.log (2 * θ) + (Real.log m - Real.log p) := by
    rw [one_div, Real.log_inv, hq, Real.log_div (by positivity) hm.ne', Real.log_mul (by positivity) hp.ne']
    ring
  have hφ1 : logInProof_22 (2 * θ) = 2 * θ * (1 + -Real.log (2 * θ)) := by unfold logInProof_22; ring
  have hφ2 : m * logInProof_22 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold logInProof_22
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have hL1Impl : 0 ≤ -Real.log (2 * θ) := by
    have : Real.log (2 * θ) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
    linarith
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp hpmImpl
    linarith
  rw [hφ1, hφ2]
  rw [hmqImpl, logInProof_152] at hsum
  set L1 := -Real.log (2 * θ)
  set L2 := Real.log m - Real.log p
  have hA : 0 ≤ (n : ℝ) * θ * p * (L1 + L2) := by positivity
  have hB : 0 ≤ (n : ℝ) * θ * p * (L1 * L2) := by positivity
  nlinarith [hA, hB]

private theorem sumLeLog_26 {ε θ τ p m w : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (A B : ℤ → ℝ)
    (hA0Impl : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k) (hLamMembership : ∀ k ∈ s, A k ≤ p) (hε : 0 < ε) (hSubMemPow : ε ≤ 1)
    (hValuePos_26 : 0 < θ) (hθ : θ ≤ 1 / 16) (inlInProof_57 : 0 < τ) (differentiableOnEqExp : Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ))
    (hξ : θ / τ + 2 * θ ≤ 1 / 2) (logInProof_170 : 2 * logInProof_22 (θ / τ + 2 * θ) ≤ ε / 256) (hp : 0 < p)
    (hpmImpl : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, negMulLogInProof_3 (A k) (B k) ≤ ε / 256 * n * (m * logInProof_22 (p / m) + 2 * (m * w)) := by
  have hm : 0 < m := lt_of_lt_of_le hp hpmImpl
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hφ2 : m * logInProof_22 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold logInProof_22
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp hpmImpl
    linarith
  have hRangeEqInfinitePlace_2 : ∀ c : ℝ, 0 ≤ c → ∑ k ∈ s, A k * c ≤ n * p * c := by
    intro c hc
    calc ∑ k ∈ s, A k * c ≤ ∑ k ∈ s, p * c := sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hLamMembership k hk) hc
      _ = n * p * c := by rw [sum_const, hs, nsmul_eq_mul]; ring
  rw [hφ2]
  rcases le_or_gt p (τ * m) with finsuppSingle_53 | expInProof_151
  ·
    set o := ε / 256 with ho
    have hONonneg_2 : 0 < o := by positivity
    have hPrimrecSuccIdentity : o ≤ 1 / 2 := by rw [ho]; linarith
    have hinv : 1 / o = 256 / ε := by rw [ho]; field_simp
    have hlo : Real.log (1 / (1 - o)) ≤ 2 * o := logLeMul_29 hONonneg_2.le hPrimrecSuccIdentity
    have hAlgebraMapNeZero : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have step : ∀ k ∈ s, negMulLogInProof_3 (A k) (B k) ≤ A k * Real.log (256 / ε) + B k * (2 * o) := by
      intro k hk
      have h1 := logBound_614 (hA0Impl k hk) (hB0 k hk) hONonneg_2 (by linarith)
      rw [hinv] at h1
      have h2 := mul_le_mul_of_nonneg_left hlo (hB0 k hk)
      linarith
    have hsum : ∑ k ∈ s, negMulLogInProof_3 (A k) (B k) ≤ n * p * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by
      calc ∑ k ∈ s, negMulLogInProof_3 (A k) (B k) ≤ ∑ k ∈ s, (A k * Real.log (256 / ε) + B k * (2 * o)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact hRangeEqInfinitePlace_2 _ hAlgebraMapNeZero
    have hInrIdentity_2 : Real.log (1 / τ) ≤ Real.log m - Real.log p := by
      rw [← Real.log_div hm.ne' hp.ne']
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ inlInProof_57 hp]; linarith
    have hplImpl : p * Real.log (256 / ε) ≤ o * (p * (Real.log m - Real.log p)) := by
      have := mul_le_mul_of_nonneg_left (differentiableOnEqExp.trans (mul_le_mul_of_nonneg_left hInrIdentity_2 hONonneg_2.le)) hp.le
      linarith
    have hB2 := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ 2 * o)
    have e1 := mul_le_mul_of_nonneg_left hplImpl hN
    have e2 : (n : ℝ) * θ * p * o ≤ n * p * o / 16 := by
      have : 0 ≤ (n : ℝ) * p * o := by positivity
      nlinarith
    have e3Impl : 0 ≤ (n : ℝ) * p * o := by positivity
    nlinarith [e1, e2, e3Impl, hB2, hsum]
  ·
    set ξ := θ / τ + 2 * θ with intermediateFieldMemAdjoinSimple_2
    have hValueNeZero_17 : 0 < ξ := by positivity
    have hLogIdentity_347 : Real.log (1 / (1 - ξ)) ≤ 2 * ξ := logLeMul_29 hValueNeZero_17.le hξ
    have hAlgebraMapNeZero : 0 ≤ Real.log (1 / ξ) := Real.log_nonneg (by rw [le_div_iff₀ hValueNeZero_17]; linarith)
    have step : ∀ k ∈ s, negMulLogInProof_3 (A k) (B k) ≤ A k * (2 * ξ) + B k * Real.log (1 / ξ) := by
      intro k hk
      have h1 := logBound_614 (hA0Impl k hk) (hB0 k hk) (by linarith : (0 : ℝ) < 1 - ξ) (by linarith)
      rw [sub_sub_cancel] at h1
      have h2 := mul_le_mul_of_nonneg_left hLogIdentity_347 (hA0Impl k hk)
      linarith
    have hSumEqBy_3 : ∑ k ∈ s, B k ≤ n * (ξ * p) := by
      have hMulEqBy_22 : m * θ ≤ θ / τ * p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ inlInProof_57]; nlinarith
      have : (n : ℝ) * m * w ≤ n * (θ / τ * p) := by
        calc (n : ℝ) * m * w ≤ n * m * θ := by gcongr
          _ = n * (m * θ) := by ring
          _ ≤ _ := by gcongr
      rw [intermediateFieldMemAdjoinSimple_2]; nlinarith
    have hsum : ∑ k ∈ s, negMulLogInProof_3 (A k) (B k) ≤ n * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) := by
      calc ∑ k ∈ s, negMulLogInProof_3 (A k) (B k) ≤ ∑ k ∈ s, (A k * (2 * ξ) + B k * Real.log (1 / ξ)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * (2 * ξ) + (∑ k ∈ s, B k) * Real.log (1 / ξ) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact hRangeEqInfinitePlace_2 _ (by positivity)
    have hφ : logInProof_22 ξ = ξ * (1 + Real.log (1 / ξ)) := by
      unfold logInProof_22; rw [one_div, Real.log_inv]; ring
    rw [hφ] at logInProof_170
    have e1 : (n : ℝ) * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) ≤ n * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) := by
      have : 0 ≤ (n : ℝ) * p * ξ * Real.log (1 / ξ) := by positivity
      nlinarith
    have e2 : (n : ℝ) * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) ≤ n * p * (ε / 256) :=
      mul_le_mul_of_nonneg_left logInProof_170 (by positivity)
    have e3Impl : 0 ≤ (n : ℝ) * p * (Real.log m - Real.log p) := by positivity
    have e4 : 0 ≤ (n : ℝ) * (m * w) := by positivity
    have e5 : 0 ≤ ε / 256 := by positivity
    nlinarith [mul_nonneg e5 e3Impl, mul_nonneg e5 e4]

theorem sumLeLog_6 {ε θ : ℝ} (hε : 0 < ε) (hSubMemPow : ε ≤ 1) (hθ : LogCondition_28 ε θ) (s : Finset ℤ) (n : ℕ)
    (hs : s.card = n) (A B C D : ℤ → ℝ) (p m w : ℝ) (hA0Impl : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k)
    (hC0Impl : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (hLamMembership : ∀ k ∈ s, A k ≤ p) (hMaxBound_2 : ∀ k ∈ s, D k ≤ m)
    (hp0 : 0 ≤ p) (hpmImpl : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p)
    (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, (negMulLogInProof_3 (A k) (B k) + negMulLogInProof_3 (C k) (D k)) ≤
      ε / 128 * n * (m * logInProof_22 (p / m) + m * w) := by
  obtain ⟨hValuePos_26, hAevalIdentityBound, hNegMulLog, τ, inlInProof_57, -, differentiableOnEqExp, hξ, logInProof_170⟩ := hθ
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases eq_or_lt_of_le hp0 with hp | hp
  · subst hp
    have hA : ∀ k ∈ s, A k = 0 := fun k hk => le_antisymm (hLamMembership k hk) (hA0Impl k hk)
    have hCs : ∑ k ∈ s, C k ≤ 0 := by simpa using hC
    have hC' : ∀ k ∈ s, C k = 0 := fun k hk =>
      le_antisymm ((Finset.single_le_sum hC0Impl hk).trans hCs) (hC0Impl k hk)
    have hz : ∑ k ∈ s, (negMulLogInProof_3 (A k) (B k) + negMulLogInProof_3 (C k) (D k)) = 0 :=
      sum_eq_zero fun k hk => by simp [hA k hk, hC' k hk, negMulLogInProof_3]
    rw [hz]
    have hm0 : 0 ≤ m := hpmImpl
    simp only [zero_div, logInProof_22, zero_mul, sub_zero, mul_zero, zero_add]
    positivity
  · have hm : 0 < m := lt_of_lt_of_le hp hpmImpl
    have hCD := sumLeLog_22 s n hs C D hC0Impl hD0 hMaxBound_2 hValuePos_26 hAevalIdentityBound hp hpmImpl hC
    have hAB := sumLeLog_26 s n hs A B hA0Impl hB0 hLamMembership hε hSubMemPow hValuePos_26 hAevalIdentityBound inlInProof_57 differentiableOnEqExp hξ logInProof_170 hp hpmImpl hw0 hw hB
    rw [sum_add_distrib]
    have hM : p ≤ m * logInProof_22 (p / m) := by
      have hφ2 : m * logInProof_22 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
        unfold logInProof_22
        rw [Real.log_div hp.ne' hm.ne']
        field_simp
        ring
      have hL2 : 0 ≤ Real.log m - Real.log p := by
        have := Real.log_le_log hp hpmImpl
        linarith
      rw [hφ2]
      nlinarith
    set M := m * logInProof_22 (p / m)
    have hNLeAdd : 0 ≤ (n : ℝ) * M := mul_nonneg hN (hp.le.trans hM)
    have h1 := mul_le_mul_of_nonneg_right hNegMulLog hNLeAdd
    have hmw : 0 ≤ (n : ℝ) * (m * w) := by positivity
    nlinarith [h1, hNLeAdd, hmw]

end Corollaries.SumProduct.NegMulLogEqOrLtOfLeTheory
