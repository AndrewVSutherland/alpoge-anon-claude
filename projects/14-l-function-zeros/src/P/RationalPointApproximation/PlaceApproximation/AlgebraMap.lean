module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation.CharZeroIsAlgClosedCondition_9


theorem algebraMapInProof_58 {G A ρ o algebraMapInProof θ e κ c : ℝ} (hG : 7 ≤ G) (hA : 1 ≤ A) (pointInProof_17 : A ≤ G) (hρ : 2 ≤ ρ)
    (hGBound_2 : ρ ≤ G) (ho : 0 < o) (hOBound_3 : G⁻¹ ≤ o) (hOBound_4 : o ≤ ρ⁻¹) (hAlgebraMapLeT : 100 ≤ algebraMapInProof) (hθ : 0 < θ)
    (hLe_99 : θ ≤ ρ) (hAlgebraMapBound_11 : θ ≤ 4 * algebraMapInProof * o) (he : 0 ≤ e) (hκ : 0 ≤ κ)
    (hX : e + 2 * κ ≤ ((200 * G ^ 9)⁻¹) ^ 4) (hc : 300 ≤ c) :
    let t := G ^ 6; let r := 2 * G ^ 2; let r' := 4 * G ^ 7; let ε := (100 * G ^ 3)⁻¹
    let γ := c * algebraMapInProof * ρ ^ 2 * o
    (A * ρ) ^ 2 / (2 * t) + (e + κ) + 8 * A * ρ * θ ≤ A * γ ∧
    r * √(2 * (e + κ)) + ε + A * θ * (10 * ρ + 5 * θ) ≤ A * γ ∧
    2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) + A * θ * (10 * ρ + 5 * θ) ≤ A * γ ∧
    (A * (ρ + θ) + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (r + 2 * (ρ + θ)) * √(2 * (e + κ)) + A * θ * (20 * ρ + 10 * θ) ≤ A * γ ∧
    2 * ρ * (e + 2 * θ) ≤ γ ∧
    2 * ρ * ((ρ + θ + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (r + 2 * (ρ + θ)) * √(2 * (e + κ)) + 10 * θ * (ρ + θ + 1)) ≤ γ := by
  intro t r r' ε γ
  have ht : t = G ^ 6 := rfl
  have hr : r = 2 * G ^ 2 := rfl
  have hr' : r' = 4 * G ^ 7 := rfl
  have hε : ε = (100 * G ^ 3)⁻¹ := rfl
  have hγ : γ = c * algebraMapInProof * ρ ^ 2 * o := rfl
  clear_value t r r' ε γ
  subst ht hr hr' hε hγ
  have hG0Impl : 0 < G := by linarith
  have hA0Impl : 0 < A := by linarith
  have kInProof : 0 < ρ := by linarith
  have hAlgebraMapNonneg : 0 < algebraMapInProof := by linarith
  have hPowLePowOfLeOne : θ ≤ G := hLe_99.trans hGBound_2
  have hMap_14 : 0 < 2 * G ^ 6 := by have := pow_pos hG0Impl 6; linarith
  have h7 : 1 ≤ G ^ 7 := one_le_pow₀ (by linarith)
  have liftInProof_38 : 7 * G ≤ G ^ 2 := by linarith [mul_le_mul_of_nonneg_right hG hG0Impl.le]
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = G⁻¹ := ⟨_, rfl⟩
  rw [← hudef] at hOBound_3
  have hu0 : 0 < u := by rw [hudef]; exact inv_pos.mpr hG0Impl
  have hu : G * u = 1 := by rw [hudef]; exact mul_inv_cancel₀ hG0Impl.ne'
  have hpowImpl : ∀ n : ℕ, (G * u) ^ n = 1 := fun n => by rw [hu, one_pow]
  have hMvPolynomialIdentity_58 : 7 * u ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hG hu0.le]
  have hu1 : u ≤ 1 := by linarith
  have hu2 : u ^ 2 ≤ u := by linarith [mul_le_mul_of_nonneg_left hu1 hu0.le]
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hPowEqPowPos_23 : 0 < u ^ 3 := pow_pos hu0 3
  have hPowEqHmarked : (100 * G ^ 3)⁻¹ = u ^ 3 / 100 := by rw [hudef]; ring
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = u ^ 9 / 200 := ⟨_, rfl⟩
  have hEvalIdentity_3 : (200 * G ^ 9)⁻¹ = δ := by rw [hδ, hudef]; ring
  rw [hEvalIdentity_3] at hX
  have hValueNonneg : 0 < δ := by rw [hδ]; exact div_pos (pow_pos hu0 9) (by norm_num)
  have hδ1 : δ ≤ 1 := by
    have := pow_le_one₀ (n := 9) hu0.le hu1
    rw [hδ]; linarith
  have hIsUnitIdentity_3 : δ ≤ u ^ 2 := by
    have := pow_le_pow_of_le_one hu0.le hu1 (by norm_num : 2 ≤ 9)
    rw [hδ]; linarith [pow_pos hu0 9]
  have hδ2 : δ ^ 2 ≤ δ := by linarith [mul_le_mul_of_nonneg_left hδ1 hValueNonneg.le]
  have hLe_104 : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one hValueNonneg.le hδ1 (by norm_num)
  have hClosedBallMembership : 0 ≤ e + 2 * κ := by linarith
  have hPowIdentity_331 : e + 2 * κ ≤ δ ^ 2 := hX.trans hLe_104
  have hMulEqLinearCombination_2 : G * δ = u ^ 8 / 200 := by rw [hδ]; linear_combination u ^ 8 / 200 * hpowImpl 1
  have hPowEqLinearCombination_4 : G ^ 2 * δ = u ^ 7 / 200 := by rw [hδ]; linear_combination u ^ 7 / 200 * hpowImpl 2
  have hPowEqLinearCombination_2 : G ^ 6 * δ = u ^ 3 / 200 := by rw [hδ]; linear_combination u ^ 3 / 200 * hpowImpl 6
  have hPowEqLinearCombination_5 : G ^ 7 * δ = u ^ 2 / 200 := by rw [hδ]; linear_combination u ^ 2 / 200 * hpowImpl 7
  have hPowEqPowLePowOfLeOne_17 : u ^ 7 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hPowEqPowLePowOfLeOne_4 : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hS0 : 0 ≤ √(2 * (e + κ)) := Real.sqrt_nonneg _
  have hR0Impl : 0 ≤ √(e + 2 * κ) := Real.sqrt_nonneg _
  have hR : √(e + 2 * κ) ≤ δ :=
    calc √(e + 2 * κ) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt hPowIdentity_331
      _ = δ := Real.sqrt_sq hValueNonneg.le
  have hS : √(2 * (e + κ)) ≤ 2 * δ :=
    calc √(2 * (e + κ)) ≤ √((2 * δ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      _ = 2 * δ := Real.sqrt_sq (by linarith)
  have hY0Impl : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hClosedBallMembership _
  have hY : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ δ :=
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ (δ ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hClosedBallMembership hX (by norm_num)
      _ = δ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hValueNonneg.le]; norm_num
  have hQ : √(4 * G ^ 7 + 1) ≤ 3 * G ^ 4 :=
    calc √(4 * G ^ 7 + 1) ≤ √((3 * G ^ 4) ^ 2) := Real.sqrt_le_sqrt (by
          linarith [mul_le_mul_of_nonneg_left hG (by linarith : (0:ℝ) ≤ G ^ 7)])
      _ = 3 * G ^ 4 := Real.sqrt_sq (by positivity)
  have mvPolynomialInProof_56 : (A * ρ) ^ 2 / (2 * G ^ 6) ≤ u ^ 2 / 2 := by
    have hMulEqMulLeMul_3 : A * ρ ≤ G * G := mul_le_mul pointInProof_17 hGBound_2 kInProof.le hG0Impl.le
    have h := mul_le_mul hMulEqMulLeMul_3 hMulEqMulLeMul_3 (mul_pos hA0Impl kInProof).le (mul_pos hG0Impl hG0Impl).le
    rw [div_le_iff₀ hMap_14, show u ^ 2 / 2 * (2 * G ^ 6) = G ^ 4 by
      linear_combination G ^ 4 * hpowImpl 2]
    linarith
  have hPowIdentity_545 : e + κ ≤ u ^ 2 := by linarith
  have hPowIdentity_638 : κ ≤ u ^ 2 := by linarith
  have hPowIdentity_740 : u ^ 3 / 100 ≤ u ^ 2 := by linarith
  have hPowEqBy_511 : 2 * G ^ 2 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (by positivity : (0:ℝ) ≤ 2 * G ^ 2)
    linarith
  have mulOneEnd : 2 * (4 * G ^ 7 + 1) * √(e + 2 * κ) ≤ u ^ 2 := by
    have h := mul_le_mul (show 4 * G ^ 7 + 1 ≤ 5 * G ^ 7 by linarith) hR hR0Impl (by linarith)
    linarith
  have hPowEqBy_702 : 4 * G ^ 7 * √(2 * (e + κ)) ≤ u ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hS (show (0:ℝ) ≤ 4 * G ^ 7 by linarith)
    linarith
  have mvPolynomialCodRestrict : (A * (ρ + θ) + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h1 : A * (ρ + θ) ≤ G * (2 * G) := mul_le_mul pointInProof_17 (by linarith) (by linarith) hG0Impl.le
    have h0 : 0 ≤ A * (ρ + θ) + 2 * G ^ 2 := by
      linarith [mul_nonneg hA0Impl.le (by linarith : (0:ℝ) ≤ ρ + θ), sq_nonneg G]
    have hb : A * (ρ + θ) + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ hMap_14, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * hpowImpl 2]
    linarith
  have upperHalfPlaneOfComplex : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) ≤ 8 * u ^ 2 := by
    have h0 : 0 ≤ ρ + θ + 2 * G ^ 2 := by linarith [sq_nonneg G]
    have hb : ρ + θ + 2 * G ^ 2 ≤ 4 * G ^ 2 := by linarith
    have h := mul_le_mul hb hb h0 (by positivity)
    rw [div_le_iff₀ hMap_14, show 8 * u ^ 2 * (2 * G ^ 6) = 16 * G ^ 4 by
      linear_combination 16 * G ^ 4 * hpowImpl 2]
    linarith
  have hPowEqBy_517 : 5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ u ^ 2 := by
    have h := mul_le_mul hQ hY hY0Impl (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 10 * G ^ 2 by positivity)
    linarith
  have hPowEqBy_481 : (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) ≤ u ^ 2 := by
    have hb : 2 * G ^ 2 + 2 * (ρ + θ) ≤ 3 * G ^ 2 := by linarith
    have h := mul_le_mul hb hS hS0 (by positivity)
    linarith
  have mulIdentity_28 : 2 * ρ * e ≤ u ^ 2 := by
    have h := mul_le_mul hGBound_2 (show e ≤ δ by linarith) he hG0Impl.le
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = algebraMapInProof * ρ ^ 2 * o := ⟨_, rfl⟩
  have hToSubfieldIdentity : c * algebraMapInProof * ρ ^ 2 * o = c * K := by rw [hK]; ring
  rw [hPowEqHmarked, hToSubfieldIdentity]
  have hPowEqLeTrans_16 : 400 ≤ algebraMapInProof * ρ ^ 2 := by
    linarith [mul_le_mul hAlgebraMapLeT (show (4:ℝ) ≤ ρ ^ 2 by linarith [mul_le_mul hρ hρ (by norm_num) kInProof.le]) (by norm_num) hAlgebraMapNonneg.le]
  have hKu : 400 * u ≤ K := by
    have h1 := mul_le_mul_of_nonneg_right hPowEqLeTrans_16 hu0.le
    have h2 := mul_le_mul_of_nonneg_left hOBound_3 (mul_nonneg hAlgebraMapNonneg.le (sq_nonneg ρ))
    rw [hK]; linarith
  have hK0 : 0 ≤ K := by linarith
  have hMulEqBy_245 : ρ * θ ≤ 2 * K := by
    have h1 := mul_le_mul_of_nonneg_left hAlgebraMapBound_11 kInProof.le
    have h2 := mul_le_mul_of_nonneg_right hρ (mul_nonneg (mul_nonneg hAlgebraMapNonneg.le kInProof.le) ho.le)
    rw [hK]; linarith
  have hPowEqBy_446 : ρ ^ 2 * θ ≤ 4 * K := by
    have h1 := mul_le_mul_of_nonneg_left hAlgebraMapBound_11 (sq_nonneg ρ)
    rw [hK]; linarith
  have hMulEqOne_7 : θ ^ 2 ≤ ρ * θ := by linarith [mul_le_mul_of_nonneg_right hLe_99 hθ.le]
  have hPowEqMulLeMulOfNonnegLeft_15 : ρ * θ ^ 2 ≤ ρ ^ 2 * θ := by linarith [mul_le_mul_of_nonneg_left hMulEqOne_7 kInProof.le]
  have hMulEqMulLeMulOfNonnegLeft_16 : A * (ρ * θ) ≤ A * (2 * K) := mul_le_mul_of_nonneg_left hMulEqBy_245 hA0Impl.le
  have hPowEqMulLeMulOfNonnegLeft_16 : A * θ ^ 2 ≤ A * (2 * K) := mul_le_mul_of_nonneg_left (hMulEqOne_7.trans hMulEqBy_245) hA0Impl.le
  have hAK : K ≤ A * K := by linarith [mul_le_mul_of_nonneg_right hA hK0]
  have hcKImpl : 300 * K ≤ c * K := mul_le_mul_of_nonneg_right hc hK0
  have hAEqMatrix : 300 * (A * K) ≤ A * (c * K) := by
    linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hA0Impl.le hK0)]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hB : (ρ + θ + 2 * G ^ 2) ^ 2 / (2 * G ^ 6) + 4 * (u ^ 3 / 100) +
      5 * (2 * G ^ 2) * √(4 * G ^ 7 + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
      (2 * G ^ 2 + 2 * (ρ + θ)) * √(2 * (e + κ)) + 10 * θ * (ρ + θ + 1) ≤
      15 * u ^ 2 + 10 * θ * (ρ + θ + 1) := by linarith
  have h6Impl := mul_le_mul_of_nonneg_left hB (by linarith : (0:ℝ) ≤ 2 * ρ)
  have hIsUnitEqBy_3 : ρ * u ^ 2 ≤ u := by
    have h := mul_le_mul_of_nonneg_right hGBound_2 (sq_nonneg u)
    linarith [show G * u ^ 2 = u by linear_combination u * hu]
  linarith

end ArtinLSeries.PlaceApproximation.CharZeroIsAlgClosedCondition_9
