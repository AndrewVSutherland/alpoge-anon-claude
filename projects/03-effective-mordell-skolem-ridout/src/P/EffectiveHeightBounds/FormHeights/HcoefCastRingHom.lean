module
public import P.EffectiveHeightBounds.FormHeights.ArithmeticRoth5

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

theorem hcoefCastRingHom {A : ℕ → ℕ → ℕ → ℕ} (hL : ComputableCondition_24 A) (hP : NumberFieldFormHeightCondition_11) (hS : PolynomialNatDegreeCondition_11)
    (hM : PolynomialNatDegreeCondition_13) (hR : PolynomialNatDegreeCondition_17) (hH : NumberFieldMaxCondition_2) (iSupConstZero : PolynomialNatDegreeCondition_9) (hB : NumberFieldFormHeightCondition) :
    ComputableCondition_37 (arithmeticRoth_48 A) := by
  intro k d t F _ _ hd σ α P hP0 hdegImpl β hβ hNeInProof
  obtain ⟨hM1, hcoefImpl⟩ := hM k P hP0 hdegImpl
  set M := (P.map (Int.castRingHom ℂ)).mahlerMeasure with hMdefImpl
  have hMPos : 0 < M := by linarith
  obtain ⟨hα0, logHeightInProof_15⟩ := hB.1 F 1 ![α]
  set hh := formHeightLog ![α] with isLocalInProof
  have hh1Impl : 1 ≤ hh := by linarith
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have hA0Impl : (0 : ℝ) ≤ A (k + 1) d t := Nat.cast_nonneg _
  have hcast : (arithmeticRoth_48 A k d t : ℝ) = (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
    simp only [arithmeticRoth_48]; push_cast; ring
  rw [hcast]
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hLogEqLogNonneg_28 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLamBound_6 : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤ M ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  by_cases hPa : Polynomial.aeval (σ α) P = 0
  · have hsep := iSupConstZero k P hP0 hdegImpl (σ α) β hPa hβ (Ne.symm hNeInProof)
    refine le_trans ?_ hsep
    apply mul_le_mul _ hLamBound_6 (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * (k + 2) ≤ ((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh := by
      have h1 : (k : ℝ) * (k + 2) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
        have : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d := by positivity
        nlinarith
      have h2 : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by positivity
      nlinarith
    linarith
  have hsum := hS F σ k α P hdegImpl
  have hne0 : ∑ j, σ (arithmeticRoth_66 k α j) * (supportInProof k P j : ℂ) ≠ 0 := hsum ▸ hPa
  have hlinImpl := hL (k + 1) d t F hd σ (arithmeticRoth_66 k α) (supportInProof k P) hne0
  rw [← hsum] at hlinImpl
  have oneLeExpExp := hR k P hdegImpl (σ α) β hβ
  have hcvImpl : supportInProof k P ≠ 0 := by
    intro h; apply hne0; simp [h]
  have hs1 : 1 ≤ arithmeticRoth_4 (supportInProof k P) := hB.2 _ _ hcvImpl
  obtain ⟨hp0, hph⟩ := hB.1 F (k + 1) (arithmeticRoth_66 k α)
  have hpowImpl := hP F k α
  have hEvalDistinct : formHeightLog (arithmeticRoth_66 k α) ≤ ((k : ℝ) + 1) * hh := by
    have e1 : formHeightLog (arithmeticRoth_66 k α) = hh + (formHeight (arithmeticRoth_66 k α) - formHeight ![α]) := by
      simp only [isLocalInProof, formHeightLog]; ring
    rw [e1]
    have : (k : ℝ) * formHeight ![α] ≤ k * hh := mul_le_mul_of_nonneg_left (by linarith) hk0Impl
    nlinarith
  have logMax_18 := hH F σ α
  rw [hd] at logMax_18
  set HsImpl := max 1 ‖σ α‖ with hHs
  have hLeMaxLeftIdentity_40 : 1 ≤ HsImpl := le_max_left _ _
  set E : ℝ := ((k + 1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1) with hE
  have naturalInProof_42 : E = (k : ℝ) + 1 / ((t : ℝ) + 1) := by rw [hE]; push_cast; ring
  have hE0 : 0 ≤ E := by rw [naturalInProof_42]; positivity
  have hsup : (2 ^ k * M) ^ (-E) ≤ arithmeticRoth_4 (supportInProof k P) ^ (-E) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hcoefImpl (by linarith)
  have hAddLePmin : (0 : ℝ) < 2 ^ k := by positivity
  have hsplit : (2 ^ k * M) ^ (-E) = Real.exp (-(k * Real.log 2 * E)) * M ^ (-E) := by
    rw [Real.mul_rpow hAddLePmin.le hMPos.le, Real.rpow_def_of_pos hAddLePmin, Real.log_pow]; ring_nf
  have hY : 0 < 2 ^ k * HsImpl ^ k * M := by positivity
  have key : Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E))
      ≤ ‖σ α - β‖ * (2 ^ k * HsImpl ^ k * M) := by
    calc _ = Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * (2 ^ k * M) ^ (-E) := by rw [hsplit]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * arithmeticRoth_4 (supportInProof k P) ^ (-E) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ ≤ ‖Polynomial.aeval (σ α) P‖ := hlinImpl
      _ ≤ ‖σ α - β‖ * 2 ^ k * HsImpl ^ k * M := oneLeExpExp
      _ = ‖σ α - β‖ * (2 ^ k * HsImpl ^ k * M) := by ring
  have hMulEqOne_2 : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M = M ^ (-E) := by
    rw [naturalInProof_42]
    conv_lhs => rw [show M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M =
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hMPos]; ring_nf
  have hLinearMapEqInfEqRight : HsImpl ^ k ≤ Real.exp ((k : ℝ) * (d * formHeight ![α])) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) logMax_18 k
  have hPowEqExp_2 : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [← Real.exp_log hAddLePmin, Real.log_pow]
  have hexpImpl : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      (2 ^ k * HsImpl ^ k) ≤
      Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * Real.exp (-(k * Real.log 2 * E)) := by
    calc _ ≤ Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (Real.exp (k * Real.log 2) * Real.exp ((k : ℝ) * (d * formHeight ![α]))) := by
          rw [hPowEqExp_2]; gcongr
      _ = Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh) +
            (k * Real.log 2 + (k : ℝ) * (d * formHeight ![α]))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α)) + -(k * Real.log 2 * E)) := by
          apply Real.exp_le_exp.mpr
          have h1 : (A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α) ≤ (A (k + 1) d t : ℝ) * ((k + 1) * hh) :=
            mul_le_mul_of_nonneg_left hEvalDistinct hA0Impl
          have h2 : (k : ℝ) * Real.log 2 * E ≤ k * 1 * (k + 1) := by
            rw [naturalInProof_42]
            have ha : (k : ℝ) * Real.log 2 ≤ k * 1 := mul_le_mul_of_nonneg_left hLogIdentity_3 hk0Impl
            have hb : (k : ℝ) + 1 / ((t : ℝ) + 1) ≤ k + 1 := by linarith
            exact mul_le_mul ha hb (by positivity) (by positivity)
          have h3 : (k : ℝ) * (d * formHeight ![α]) ≤ k * d * hh := by
            have hc : (d : ℝ) * formHeight ![α] ≤ d * hh := mul_le_mul_of_nonneg_left (by linarith) hd0Impl
            have := mul_le_mul_of_nonneg_left hc hk0Impl
            linarith
          have h4 : (k : ℝ) * Real.log 2 ≤ k := mul_le_of_le_one_right hk0Impl hLogIdentity_3
          have h5 : (2 * (k : ℝ) * (k + 2) + 1) ≤ (2 * (k : ℝ) * (k + 2) + 1) * hh :=
            le_mul_of_one_le_right (by positivity) hh1Impl
          have h6Impl : (k : ℝ) * 1 * (k + 1) + k ≤ 2 * k * (k + 2) + 1 := by
            have := sq_nonneg ((k : ℝ) + 1)
            linarith only [this]
          linarith only [h1, h2, h3, h4, h5, h6Impl]
      _ = Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * Real.exp (-(k * Real.log 2 * E)) := by
          rw [← Real.exp_add]
  have hfin : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * (2 ^ k * HsImpl ^ k * M) ≤ ‖σ α - β‖ * (2 ^ k * HsImpl ^ k * M) := by
    calc _ = (Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (2 ^ k * HsImpl ^ k)) * (M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M) := by ring
      _ ≤ (Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * Real.exp (-(k * Real.log 2 * E))) *
          M ^ (-E) := by rw [hMulEqOne_2]; exact mul_le_mul_of_nonneg_right hexpImpl (by positivity)
      _ = Real.exp (-((A (k + 1) d t : ℝ) * formHeightLog (arithmeticRoth_66 k α))) * (Real.exp (-(k * Real.log 2 * E)) * M ^ (-E)) := by
          ring
      _ ≤ ‖σ α - β‖ * (2 ^ k * HsImpl ^ k * M) := key
  exact le_of_mul_le_mul_right hfin hY

end Arithmetic.Roth.Subspace
