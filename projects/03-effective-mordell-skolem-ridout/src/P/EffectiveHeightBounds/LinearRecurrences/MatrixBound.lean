import P.EffectiveHeightBounds.LinearRecurrences.Matrix
import P.EffectiveHeightBounds.LinearRecurrences.ValueNonnegLogBound
import P.EffectiveHeightBounds.LinearRecurrences.AddDivDivLeDivOfNonnegRight
import P.EffectiveHeightBounds.LinearRecurrences.HeightIdentity

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

private theorem formHeightNonpos_2 {K : Type} [Field K] [NumberField K] : formHeightInProof (0 : K) ≤ 0 := by
  have := (valueNonnegLogBound K).1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem formHeightNonpos {K : Type} [Field K] [NumberField K] : formHeightInProof (1 : K) ≤ 0 := by
  have := (valueNonnegLogBound K).2.1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem mulLeAdd_40 {K : Type} [Field K] [NumberField K] (z : ℤ) (D₀ : ℕ)
    (hz : |z| ≤ D₀) (y : K) : formHeightInProof ((z : K) * y) ≤ D₀ + formHeightInProof y := by
  have h0 := ((addDivDivLeDivOfNonnegRight heightIdentity_3) K (z : K) y).1
  have h1 := (valueNonnegLogBound K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  have h3 : |(z : ℝ)| ≤ D₀ := by exact_mod_cast hz
  linarith

private theorem logLeOne : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem coeffLeAdd_4 {K : Type} [Field K] [NumberField K] {m : ℕ} (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hP : ∀ l, formHeightInProof (P.coeff l) ≤ F) (hQ : ∀ i l, formHeightInProof ((Q i).coeff l) ≤ F)
    (ha : ∀ i, formHeightInProof (a i) ≤ A) (l : ℕ) :
    formHeightInProof ((P + ∑ i, C (a i) * X * Q i).coeff l) ≤ (m + 1) * (F + A + 1) := by
  have hmul := fun y z : K => (addDivDivLeDivOfNonnegRight heightIdentity_3) K y z
  have hCoeffEqConstantCoeff : ∀ i, formHeightInProof ((X * Q i).coeff l) ≤ F := fun i => by
    cases l with
    | zero => rw [coeff_X_mul_zero]; exact formHeightNonpos_2.trans hF
    | succ l => rw [coeff_X_mul]; exact hQ i l
  have htermImpl : ∀ i, formHeightInProof (a i * (X * Q i).coeff l) ≤ A + F := fun i =>
    (hmul _ _).1.trans (add_le_add (ha i) (hCoeffEqConstantCoeff i))
  have hsum := (valueNonnegLogBound K).1 (Fin m) Finset.univ
    (fun i => a i * (X * Q i).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hcoeff : (P + ∑ i, C (a i) * X * Q i).coeff l =
      P.coeff l + ∑ i, a i * (X * Q i).coeff l := by
    simp only [coeff_add, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hcoeff]
  have h1 := (hmul (P.coeff l) (∑ i, a i * (X * Q i).coeff l)).2
  have h2 : ∑ i, formHeightInProof (a i * (X * Q i).coeff l) ≤ m * (A + F) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htermImpl i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have differentiableOnEqExp := logLeOne
  have h3 : (m : ℝ) * Real.log 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) logLeOne
  have h4 := hP l
  nlinarith

private theorem coeffLePow_7 {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D D₀ h : ℕ) (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, formHeightInProof (c i) ≤ h) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      formHeightInProof ((singleToNat D c e n v b).coeff l) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by
  intro n
  induction n with
  | zero => intro v b l; simpa [singleToNat] using formHeightNonpos_2
  | succ n ih =>
    intro v b l
    have hF : (0 : ℝ) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by positivity
    have hB : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by positivity
    have hstepImpl : ((m : ℝ) + 1) * (n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) + (D₀ + h) + 1) ≤
        ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have h2 : (0 : ℝ) ≤ (h : ℝ) + D₀ + 1 := by positivity
      have h3 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)]
    rw [singleToNat]
    split_ifs with hinImpl hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs
        · exact formHeightNonpos.trans hB
        · exact formHeightNonpos_2.trans hB
      · rw [coeff_zero]
        exact formHeightNonpos_2.trans hB
    · refine (coeffLeAdd_4 _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans hstepImpl
      have := mulLeAdd_40 (-e i hu.choose) D₀ (by rw [abs_neg]; exact he _ _) (c i)
      push_cast at this
      linarith [hc i]
    · refine (coeffLeAdd_4 _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans hstepImpl
      have := mulLeAdd_40 (e i hd.choose) D₀ (he _ _) (c i)
      linarith [hc i]
    · rw [Pi.zero_apply, coeff_zero]
      exact formHeightNonpos_2.trans hB

theorem matrixBound_144 {K : Type} [Field K] [NumberField K] {s m : ℕ} (D₀ h : ℕ)
    (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, formHeightInProof (c i) ≤ h) (a b : Fin s → Fin (2 * arithmeticRoth_8 s D₀)) (l : ℕ) :
    formHeightInProof ((matrixInProof_309 D₀ c e a b).coeff l) ≤ arithmeticRoth_17 s m D₀ h := by
  have hR := coeffLePow_7 (arithmeticRoth_8 s D₀) D₀ h c e he hc (arithmeticRoth_14 s D₀)
  simp only [matrixInProof_309, finsetSum_coeff, coeff_C_mul]
  have htermImpl : ∀ i, formHeightInProof (c i * (singleToNat (arithmeticRoth_8 s D₀) c e (arithmeticRoth_14 s D₀)
      (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a + e i) b).coeff l) ≤
      h + arithmeticRoth_14 s D₀ * ((m : ℝ) + 1) ^ arithmeticRoth_14 s D₀ * (h + D₀ + 1) :=
    fun i => ((addDivDivLeDivOfNonnegRight heightIdentity_3) K _ _).1.trans
      (add_le_add (hc i) (hR _ _ _))
  have hsum := (valueNonnegLogBound K).1 (Fin m) Finset.univ (fun i => c i *
    (singleToNat (arithmeticRoth_8 s D₀) c e (arithmeticRoth_14 s D₀)
      (finsuppEquivFunOnFinite (arithmeticRoth_8 s D₀) a + e i) b).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htermImpl i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (m : ℝ) * Real.log 2 ≤ m :=
    mul_le_of_le_one_right (Nat.cast_nonneg m) logLeOne
  have hP : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ arithmeticRoth_14 s D₀ := by positivity
  have hinImpl : (h : ℝ) + arithmeticRoth_14 s D₀ * ((m : ℝ) + 1) ^ arithmeticRoth_14 s D₀ * (h + D₀ + 1)
      + 1 ≤ ((m : ℝ) + 1) ^ arithmeticRoth_14 s D₀ * (arithmeticRoth_14 s D₀ * (h + D₀ + 1) + 1)
        + h + 1 := by nlinarith
  have hout := mul_le_mul_of_nonneg_left hinImpl (Nat.cast_nonneg (α := ℝ) m)
  unfold arithmeticRoth_17
  push_cast
  nlinarith

end Arithmetic.Roth.Positivity
