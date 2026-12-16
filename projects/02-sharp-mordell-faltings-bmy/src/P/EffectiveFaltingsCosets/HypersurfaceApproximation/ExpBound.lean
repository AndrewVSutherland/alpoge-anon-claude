module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace GConditionCondition_4
open Arithmetic.V.EffectiveForm

variable {G : ℕ → ℕ}

theorem bStrictBound_2 (hG : ValuationCondition G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem powBoundInProof_6 (hG : ValuationCondition G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (bStrictBound_2 hG _).le

theorem monotoneGtPow (hG : ValuationCondition G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem addLeMax (hG : ValuationCondition G) (b i : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := bStrictBound_2 hG (G^[i] b)
    omega

theorem powBoundInProof_363 (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (powBoundInProof_6 hG b hij).trans (monotoneGtPow hG j hb)

theorem addLeMax_3 (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  have h2 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hG' : (G^[i] b + 2) ^ (G^[i] b + 2) ≤ G^[i + 1] b := by
    rw [Function.iterate_succ_apply']; exact hG.2 _
  have hxy : x * y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul hx hy
  have hsq : (G^[i] b + 2) ^ 2 = G^[i] b * G^[i] b + 4 * G^[i] b + 4 := by ring
  constructor <;> omega

theorem powBoundInProof_38 {G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b := by
  have h := hJImpl.2 b
  simp only [Function.iterate_one, jump] at h
  refine le_trans (powBoundInProof_6 hJImpl.1 b ?_) h
  have := addLeMax hJImpl.1 b 99
  omega

theorem expBound_22 {N C a b A B e q h β H Δ d : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : 0 ≤ h) (hβ : 0 ≤ β) (hH : 0 ≤ H) (hΔ : 1 ≤ Δ) (hd : 0 ≤ d) (he : 0 < e) (hq : 0 < q)
    (hLogBound_45 : N * e ≤ q) (h1 : N * a + C ≤ A) (h2 : C * d + N * b ≤ B) :
    C * (d + H) + N * (1 / q * h + a * (β + H) + b * Δ) ≤ 1 / e * h + A * (β + H) + B * Δ := by
  have hValuationIdentity : N * (1 / q * h) ≤ 1 / e * h := by
    rw [show N * (1 / q * h) = N * h / q by ring, show 1 / e * h = h / e by ring, div_le_div_iff₀ hq he]
    nlinarith [mul_nonneg hh (sub_nonneg.2 hLogBound_45)]
  have hA : (N * a + C) * (β + H) ≤ A * (β + H) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have hB : (C * d + N * b) * Δ ≤ B * Δ := mul_le_mul_of_nonneg_right h2 (by linarith)
  have carrierInProof_16 : C * d ≤ C * d * Δ := le_mul_of_one_le_right (mul_nonneg hC hd) hΔ
  have hMvPolynomialEqPolynomial : 0 ≤ C * β := mul_nonneg hC hβ
  nlinarith

end GConditionCondition_4
end Corollaries.LogCotangent
