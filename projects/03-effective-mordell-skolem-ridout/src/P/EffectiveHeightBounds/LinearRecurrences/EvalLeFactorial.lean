import P.EffectiveHeightBounds.LinearRecurrences.FinrankNatDegree
import P.EffectiveHeightBounds.LinearRecurrences.CardFactorial
import P.EffectiveHeightBounds.LinearRecurrences.MatrixLeadingCoeff
import P.EffectiveHeightBounds.LinearRecurrences.MatrixBound

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

theorem normLeNatDegree_2 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {q : K[X]} {h : ℕ} (hq : q ≠ 0) (hh : ∀ i, formHeightInProof (q.coeff i) ≤ h) {y : ℂ}
    (hy : (q.map σ).eval y = 0) :
    ‖y‖ ≤ ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) := by
  have hG : (1 : ℝ) ≤ ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) :=
    one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) q.natDegree])
      (one_le_pow₀ (by norm_num))
  by_cases hy1 : ‖y‖ ≤ 1
  · exact hy1.trans hG
  have hy0 : y ≠ 0 := fun h0 => hy1 (by simp [h0])
  letI : Invertible y := invertibleOfNonzero hy0
  have hr : q.reverse ≠ 0 := mt reverse_eq_zero.1 hq
  have hrh : ∀ i, formHeightInProof (q.reverse.coeff i) ≤ h := fun i => by
    rw [coeff_reverse]
    exact hh _
  have hryImpl : (q.reverse.map σ).eval y⁻¹ = 0 := by
    rw [eval_map]
    have h1 := (eval₂_reverse_eq_zero_iff σ y q).2 (by rwa [eval_map] at hy)
    simpa [invOf_eq_inv] using h1
  have hb := finrankNatDegree K σ q.reverse h hr hrh y⁻¹ (inv_ne_zero hy0) hryImpl
  have hpos : 0 < ((q.reverse.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) := by
    positivity
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
  rw [norm_inv, one_div, inv_le_inv₀ hpos hy'] at hb
  have hdegImpl : (q.reverse.natDegree : ℝ) + 1 ≤ (q.natDegree : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (reverse_natDegree_le q) 1
  calc ‖y‖ ≤ _ := hb
    _ ≤ _ := by gcongr

theorem evalNeZero_40 {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    {q : K[X]} {h : ℕ} (hq : q ≠ 0) (hh : ∀ i, formHeightInProof (q.coeff i) ≤ h) {x : ℝ}
    (hx : ((q.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h) < x) :
    q.eval₂ σ (x : ℂ) ≠ 0 := by
  intro h0
  have h1 := normLeNatDegree_2 σ hq hh (y := (x : ℂ)) (by rwa [eval_map])
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith [le_abs_self x]

theorem evalLeFactorial {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D₀ h : ℕ) (c : Fin m → K[X]) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (j : K)
    (hc : ∀ i, formHeightInProof ((c i).eval j) ≤ h) :
    formHeightInProof ((matrixLeadingCoeff D₀ c e).eval j) ≤
      factorialInProof_32 ((2 * arithmeticRoth_8 s D₀) ^ s) (arithmeticRoth_14 s D₀) (arithmeticRoth_17 s m D₀ h) := by
  rw [evalEqMatrix_6]
  have hH := (cardFactorial_12 K (Fin s → Fin (2 * arithmeticRoth_8 s D₀)) (arithmeticRoth_14 s D₀)
    (arithmeticRoth_17 s m D₀ h) (matrixInProof_309 D₀ (fun i => (c i).eval j) e)
    (matrixBound_143 D₀ _ e) (matrixBound_144 D₀ h _ e he hc)).1
  have hcard : Fintype.card (Fin s → Fin (2 * arithmeticRoth_8 s D₀)) = (2 * arithmeticRoth_8 s D₀) ^ s := by simp
  rw [hcard] at hH
  exact hH _ _

end Arithmetic.Roth.Positivity
