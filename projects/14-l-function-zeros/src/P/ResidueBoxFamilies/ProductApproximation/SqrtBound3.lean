module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.PostCarrier.XleRpowZeroTheory

theorem sqrtBound_14 {A A₁ h₁ CP x η aInProof_5 : ℝ} {n eq eA h₀ : ℕ} (frameInProof_4 : 4 ≤ A) (hA₁ : A₁ = 30 * A + 40)
    (hh₁ : A₁ ≤ h₁) (hAddBound_45 : 20 * A + 20 ≤ h₁) (scaleInProof_5 : 1 ≤ CP) (hPowLeX_3 : 10 ^ 4 ≤ x) (hValueNonneg_21 : 0 < η)
    (hη : η ≤ x ^ (-h₁)) (hn1 : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (hL0Impl : 0 ≤ Real.log x)
    (frameInProof_14 : Real.log x ^ 6 ≤ x) (xleInProof_2 : 10 ^ 4 * (CP + 1) * Real.log x ^ 6 ≤ n)
    (heq : (eq : ℝ) ≤ 2 * n * Real.log x ^ 3) (germInProof_15 : eA ≤ eq)
    (xleInProof : x ^ (2 * A + 2) < 2 ^ h₀) (realInProof_155 : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2))
    (hε0 : 0 ≤ aInProof_5) (hε : aInProof_5 ≤ (n : ℝ) ^ (-3 : ℝ) + x ^ (-(A₁ / 3))) :
    (aInProof_5 + Real.sqrt η) * n * (eq : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 ∧
    2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀) ≤ 1 / 2 ∧
    (2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀)) * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 ∧
    2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀) + 3 * η ≤ x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hLeTransIdentity_3 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0Impl : (0 : ℝ) < n := by linarith
  have hPowEqRpowNonneg_15 : ∀ a : ℝ, 0 ≤ x ^ a := fun a => Real.rpow_nonneg hx0.le a
  have xle : ∀ a b : ℝ, a ≤ b → x ^ a ≤ x ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hPowEqRpowAdd : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  have levelInProof_20 : x ^ (-1 : ℝ) ≤ 1 / 10 ^ 4 := by
    rw [Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hPowLeX_3
  have key : ∀ c : ℝ, c ≤ -A - 1 → x ^ c ≤ x ^ (-A) / 10 ^ 4 := by
    intro c hc
    calc x ^ c ≤ x ^ (-A + -1) := xle _ _ (by linarith)
      _ = x ^ (-A) * x ^ (-1 : ℝ) := (hPowEqRpowAdd _ _).symm
      _ ≤ x ^ (-A) * (1 / 10 ^ 4) := mul_le_mul_of_nonneg_left levelInProof_20 (hPowEqRpowNonneg_15 _)
      _ = x ^ (-A) / 10 ^ 4 := by ring
  have ht1Impl : x ^ (-A) ≤ 1 := (xle _ _ (by linarith)).trans_eq (Real.rpow_zero x)
  have ht0Impl : 0 ≤ x ^ (-A) := hPowEqRpowNonneg_15 _
  have hL1Impl : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he
  have hLogEqOneLePow_2 : 1 ≤ Real.log x ^ 6 := one_le_pow₀ hL1Impl
  have hLogEqBy_279 : 10 ^ 4 * Real.log x ^ 6 ≤ n := by
    nlinarith only [xleInProof_2, mul_nonneg (by linarith : (0 : ℝ) ≤ CP) (by positivity : (0 : ℝ) ≤ Real.log x ^ 6)]
  have hAddEqFrame_2 : CP ≤ x / 10 ^ 4 := by
    nlinarith only [xleInProof_2, hnx, mul_le_mul_of_nonneg_left hLogEqOneLePow_2 (by linarith : (0 : ℝ) ≤ CP + 1)]
  have heq2 : (eq : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
    calc (eq : ℝ) ^ 2 = (eq : ℝ) * eq := sq _
      _ ≤ (2 * n * Real.log x ^ 3) * (2 * n * Real.log x ^ 3) :=
          mul_self_le_mul_self (Nat.cast_nonneg _) heq
      _ = 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by ring
  have hSqrtEqSqrtNonneg_7 : Real.sqrt η ≤ x ^ (-(A₁ / 2)) := by
    have h1Impl : η ≤ x ^ (-(A₁ / 2)) * x ^ (-(A₁ / 2)) := by
      rw [hPowEqRpowAdd]; exact hη.trans (xle _ _ (by linarith))
    exact (Real.sqrt_le_sqrt h1Impl).trans_eq (Real.sqrt_mul_self (hPowEqRpowNonneg_15 _))
  have hy4Impl : Real.sqrt η ≤ x ^ (-(A₁ / 4)) := hSqrtEqSqrtNonneg_7.trans (xle _ _ (by linarith))
  have hB : CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η) ≤
      (x ^ (-3 * A - 2) / 16) * (x ^ (-3 * A - 2) / 16) := by
    calc CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)
        ≤ (x / 10 ^ 4) * x * (3 * x ^ (-(A₁ / 4))) :=
          mul_le_mul (mul_le_mul hAddEqFrame_2 hnx hn0Impl.le (div_nonneg hx0.le (by norm_num))) (by linarith)
            (add_nonneg (add_nonneg (hPowEqRpowNonneg_15 _) (hPowEqRpowNonneg_15 _)) (Real.sqrt_nonneg _))
            (mul_nonneg (div_nonneg hx0.le (by norm_num)) hx0.le)
      _ = 3 / 10 ^ 4 * (x ^ (2 : ℝ) * x ^ (-(A₁ / 4))) := by rw [Real.rpow_two]; ring
      _ = 3 / 10 ^ 4 * x ^ ((2 : ℝ) + -(A₁ / 4)) := by rw [hPowEqRpowAdd]
      _ ≤ 3 / 10 ^ 4 * (x ^ (-3 * A - 2) * x ^ (-3 * A - 2)) := by
          rw [hPowEqRpowAdd]; exact mul_le_mul_of_nonneg_left (xle _ _ (by linarith)) (by norm_num)
      _ ≤ (x ^ (-3 * A - 2) / 16) * (x ^ (-3 * A - 2) / 16) := by
          nlinarith only [mul_nonneg (hPowEqRpowNonneg_15 (-3 * A - 2)) (hPowEqRpowNonneg_15 (-3 * A - 2))]
  have hPowEqMulNonneg_7 : Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) ≤
      x ^ (-3 * A - 2) / 16 :=
    (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_mul_self (div_nonneg (hPowEqRpowNonneg_15 _) (by norm_num)))
  have coefficientNormInProof : (2 : ℝ) ^ h₀ * Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) ≤
      x ^ (-A) / 8 := by
    calc (2 : ℝ) ^ h₀ * Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η))
        ≤ (2 * x ^ (2 * A + 2)) * (x ^ (-3 * A - 2) / 16) :=
          mul_le_mul realInProof_155 hPowEqMulNonneg_7 (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (hPowEqRpowNonneg_15 _))
      _ = (x ^ (2 * A + 2) * x ^ (-3 * A - 2)) / 8 := by ring
      _ = x ^ (-A) / 8 := by rw [hPowEqRpowAdd, show 2 * A + 2 + (-3 * A - 2) = -A by ring]
  have hT2Impl : (2 : ℝ) ^ h₀ * η ≤ x ^ (-A) / 8 := by
    calc (2 : ℝ) ^ h₀ * η ≤ (2 * x ^ (2 * A + 2)) * x ^ (-h₁) :=
          mul_le_mul realInProof_155 hη hValueNonneg_21.le (mul_nonneg (by norm_num) (hPowEqRpowNonneg_15 _))
      _ = 2 * x ^ (2 * A + 2 + -h₁) := by rw [mul_assoc, hPowEqRpowAdd]
      _ ≤ 2 * (x ^ (-A) / 10 ^ 4) := by
          exact mul_le_mul_of_nonneg_left (key _ (by linarith)) (by norm_num)
      _ ≤ x ^ (-A) / 8 := by linarith
  have coefficientNormMvPolynomial : Real.sqrt (n / 2 ^ h₀) ≤ x ^ (-A) / 8 := by
    have hp : (0 : ℝ) < 2 ^ h₀ := by positivity
    have e : x ^ (-A) * x ^ (-A) * x ^ (2 * A + 2) = x ^ 2 := by
      rw [hPowEqRpowAdd, hPowEqRpowAdd, show -A + -A + (2 * A + 2) = (2 : ℝ) by ring, Real.rpow_two]
    have h1Impl : (n : ℝ) / 2 ^ h₀ ≤ (x ^ (-A) / 8) * (x ^ (-A) / 8) := by
      rw [div_le_iff₀ hp]
      calc (n : ℝ) ≤ x := hnx
        _ ≤ x ^ 2 / 64 := by nlinarith only [mul_le_mul_of_nonneg_left hPowLeX_3 hx0.le, hPowLeX_3]
        _ = (x ^ (-A) / 8) * (x ^ (-A) / 8) * x ^ (2 * A + 2) := by rw [← e]; ring
        _ ≤ (x ^ (-A) / 8) * (x ^ (-A) / 8) * 2 ^ h₀ :=
            mul_le_mul_of_nonneg_left xleInProof.le
              (mul_nonneg (div_nonneg ht0Impl (by norm_num)) (div_nonneg ht0Impl (by norm_num)))
    exact (Real.sqrt_le_sqrt h1Impl).trans_eq (Real.sqrt_mul_self (div_nonneg ht0Impl (by norm_num)))
  have hQ : (2 : ℝ) ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
      Real.sqrt (n / 2 ^ h₀) ≤ 3 * x ^ (-A) / 8 := by
    rw [mul_add]; linarith only [coefficientNormInProof, hT2Impl, coefficientNormMvPolynomial]
  have hAevalGtElim : 0 ≤ (2 : ℝ) ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
      Real.sqrt (n / 2 ^ h₀) :=
    add_nonneg (mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) hValueNonneg_21.le)) (Real.sqrt_nonneg _)
  have hyL : x ^ (-(A₁ / 3)) * n * Real.log x ^ 6 ≤ 1 / 10 ^ 4 := by
    calc x ^ (-(A₁ / 3)) * n * Real.log x ^ 6 ≤ x ^ (-(A₁ / 3)) * x * x :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnx (hPowEqRpowNonneg_15 _)) frameInProof_14 (by positivity)
            (mul_nonneg (hPowEqRpowNonneg_15 _) hx0.le)
      _ = x ^ (-(A₁ / 3) + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
      _ ≤ x ^ (-A) / 10 ^ 4 := key _ (by linarith)
      _ ≤ 1 / 10 ^ 4 := by linarith
  have hn3 : (n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ 3 = 1 := by
    rw [Real.rpow_neg hn0Impl.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero 3 hn0Impl.ne')
  have hs : aInProof_5 + Real.sqrt η ≤ (n : ℝ) ^ (-3 : ℝ) + 2 * x ^ (-(A₁ / 3)) := by
    have : Real.sqrt η ≤ x ^ (-(A₁ / 3)) := hSqrtEqSqrtNonneg_7.trans (xle _ _ (by linarith))
    linarith
  have colIdentityMemValuationSubring : (aInProof_5 + Real.sqrt η) * n * (eq : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hs0 : 0 ≤ aInProof_5 + Real.sqrt η := add_nonneg hε0 (Real.sqrt_nonneg _)
    have hK : 0 ≤ (n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) := by positivity
    calc (aInProof_5 + Real.sqrt η) * n * (eq : ℝ) ^ 2
        ≤ (aInProof_5 + Real.sqrt η) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
          mul_le_mul_of_nonneg_left heq2 (mul_nonneg hs0 hn0Impl.le)
      _ = (aInProof_5 + Real.sqrt η) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)) := by ring
      _ ≤ ((n : ℝ) ^ (-3 : ℝ) + 2 * x ^ (-(A₁ / 3))) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)) :=
          mul_le_mul_of_nonneg_right hs hK
      _ = 4 * Real.log x ^ 6 * ((n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ 3) +
            8 * (x ^ (-(A₁ / 3)) * n * Real.log x ^ 6) * (n : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 2 := by
          rw [hn3]
          have h8Impl := mul_le_mul_of_nonneg_right hyL (sq_nonneg (n : ℝ))
          have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hn0Impl.le hLeTransIdentity_3
          linarith only [h8Impl, hnn, hLogEqBy_279]
  have subIff : ∀ Q : ℝ, 0 ≤ Q → Q ≤ 3 * x ^ (-A) / 8 →
      Q * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    intro Q hAevalAevalDistinct hQ'
    have hl2Impl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hAlgebraMapNeZero : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hLogIdentity_392 : (eA : ℝ) * Real.log 2 ≤ eq :=
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hl2Impl).trans (by exact_mod_cast germInProof_15)
    have hLogEqBy_257 : ((eA : ℝ) * Real.log 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
      calc ((eA : ℝ) * Real.log 2) ^ 2 = ((eA : ℝ) * Real.log 2) * ((eA : ℝ) * Real.log 2) := sq _
        _ ≤ (eq : ℝ) * eq := mul_self_le_mul_self (mul_nonneg (Nat.cast_nonneg _) hAlgebraMapNeZero) hLogIdentity_392
        _ = (eq : ℝ) ^ 2 := (sq _).symm
        _ ≤ _ := heq2
    have e2 : x ^ (-A) * x * x = x ^ (-A + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
    have hLogEqBy_300 : Q * n * Real.log x ^ 6 ≤ 3 / 8 * (1 / 10 ^ 4) := by
      calc Q * n * Real.log x ^ 6 ≤ (3 * x ^ (-A) / 8) * x * x :=
            mul_le_mul (mul_le_mul hQ' hnx hn0Impl.le (by linarith)) frameInProof_14 (by positivity)
              (mul_nonneg (by linarith) hx0.le)
        _ = 3 / 8 * (x ^ (-A) * x * x) := by ring
        _ = 3 / 8 * x ^ (-A + 2) := by rw [e2]
        _ ≤ 3 / 8 * x ^ (-1 : ℝ) := by
            exact mul_le_mul_of_nonneg_left (xle _ _ (by linarith)) (by norm_num)
        _ ≤ 3 / 8 * (1 / 10 ^ 4) := by
            exact mul_le_mul_of_nonneg_left levelInProof_20 (by norm_num)
    calc Q * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ Q * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
          mul_le_mul_of_nonneg_left hLogEqBy_257 (mul_nonneg hAevalAevalDistinct hn0Impl.le)
      _ ≤ (n : ℝ) ^ 2 := by
          have h8Impl := mul_le_mul_of_nonneg_right hLogEqBy_300 (sq_nonneg (n : ℝ))
          linarith only [h8Impl, sq_nonneg (n : ℝ)]
  have hPowEqBy_766 : 3 * η ≤ 3 * (x ^ (-A) / 10 ^ 4) := by
    have := key (-h₁) (by linarith); linarith
  exact ⟨colIdentityMemValuationSubring, by linarith only [hQ, ht1Impl], subIff _ hAevalGtElim hQ, by linarith only [hQ, hPowEqBy_766, ht0Impl]⟩

end ArtinLSeries.CutOutInWeightImpl.PostCarrier.XleRpowZeroTheory
