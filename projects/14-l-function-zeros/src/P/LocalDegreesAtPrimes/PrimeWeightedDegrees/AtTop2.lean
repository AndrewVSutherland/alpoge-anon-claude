module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PrimesIsCoprimeCondition
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.AevalIdentity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A)

private theorem logBound_107 {R R₀ R₁ : ℕ} {C₁ C₂ C₃ C : ℝ} (h₀ : 1 ≤ R₀) (h₁ : 1 ≤ R₁) (c₁ : 0 ≤ C₁) (c₂ : 0 ≤ C₂)
    (c₃ : 0 ≤ C₃) (hC : 329 + 8 * C₁ + C₂ + 2 * C₃ ≤ C) (hR : R = 3 * R₀ + R₁) :
    Real.log 2 * (R₁ * R) + C₂ * R ^ 2 * Real.log (2 * R) + (Real.log 2 * (4 * R₁ * (R + R₀)) +
        lamBinEntropy (2 * R + 2 * R₁) + 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * lamBinEntropy (4 * R₀ + 3)) +
        3 * lamBinEntropy ((2 * R₀ + 2) * (2 * R₁) + (2 * R + 2 * R₁))) +
      C₁ * ((2 * R : ℕ) : ℝ) ^ 2 * Real.log (2 * ((1 : ℕ) : ℝ) * ((2 * R : ℕ) : ℝ)) ≤
      C * R ^ 3 * Real.log (2 * R) := by
  have n : 1 ≤ R := by omega
  have m₁ := FromColsSubTheory.logBound_25 (m := 2 * R + 2 * R₁) n (by subst hR; nlinarith)
  have m₂ := FromColsSubTheory.logBound_25 (m := 4 * R₀ + 3) n (by subst hR; nlinarith)
  have m₃ := FromColsSubTheory.logBound_25 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * R + 2 * R₁)) n (by subst hR; nlinarith)
  have hR' : (R : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast hR
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast h₀
  have r₁ : (1 : ℝ) ≤ R₁ := by exact_mod_cast h₁
  push_cast
  set r : ℝ := (R : ℝ)
  set L := Real.log (2 * r)
  have l₂ : Real.log 2 ≤ L := Real.log_le_log two_pos (by linarith)
  have l₀ : Real.log (2 * R₀) ≤ L := Real.log_le_log (by linarith) (by linarith)
  have l₄ : Real.log (2 * 1 * (2 * r)) ≤ 2 * L := by
    rw [two_mul L, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have L₀ : 0 ≤ L := l₂.trans' (Real.log_nonneg one_le_two)
  have Q₀ : 0 ≤ r ^ 2 * L := by positivity
  have Q₁ : r ^ 2 * L ≤ r * (r ^ 2 * L) := le_mul_of_one_le_left Q₀ (by linarith)
  have t₁ := mul_le_mul l₂ (show (R₁ : ℝ) * r ≤ r ^ 2 by nlinarith) (by positivity) L₀
  have t₃ := mul_le_mul l₂ (show 4 * (R₁ : ℝ) * (r + R₀) ≤ 8 * r ^ 2 by nlinarith) (by positivity) L₀
  have hMulLeMulOfNonnegLeftIdentity_44 := mul_le_mul_of_nonneg_left l₄ (show 0 ≤ C₁ * (2 * r) ^ 2 by positivity)
  have tm : C₃ * (R₀ ^ 2 * Real.log (2 * R₀)) ≤ C₃ * (r ^ 2 * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith) l₀ (Real.log_nonneg (by linarith)) (by positivity)) c₃
  have inner : C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * lamBinEntropy (4 * R₀ + 3) ≤ (C₃ + 96) * (r ^ 2 * L) := by
    push_cast at m₂
    linarith
  have t₅ := (mul_le_mul_of_nonneg_left inner (show (0 : ℝ) ≤ 2 * R₁ by positivity)).trans
    (mul_le_mul_of_nonneg_right (show (2 : ℝ) * R₁ ≤ 2 * r by linarith) (by positivity))
  have k₁ := mul_le_mul_of_nonneg_left Q₁ c₁
  have k₂ := mul_le_mul_of_nonneg_left Q₁ c₂
  have factorialBound := mul_le_mul_of_nonneg_right hC (show 0 ≤ r * (r ^ 2 * L) by positivity)
  push_cast at m₁ m₃
  nlinarith

theorem atTopInProof_7 : ∀ᶠ C in atTop, d.SupportMonomialDataCondition C := by
  obtain ⟨C₁, gam, hC₁⟩ := (d.atTopLogCondition.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, valuationLtOne_3, hC₂⟩ := (d.atTopInProof_16.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, hValuePos_31, tow⟩ := d.oneLeLog_4
  filter_upwards [eventually_ge_atTop (329 + 8 * C₁ + C₂ + 2 * C₃)] with C hC
  intro a b c E R₀ R₁ ν a_pos hab add isRelPrimeBind hOneBound_12 hOneBound_11 fin range mvPolynomialIffEval off
  have h : FromColsSubTheory.SubIffFamCondition a b c E R₀ R₁ ν := ⟨a_pos, hab, add, isRelPrimeBind, hOneBound_12, hOneBound_11, fin, range, mvPolynomialIffEval, off⟩
  have hac : a ≤ c := add ▸ Nat.le_add_right a b
  have ha : (0 : ℝ) < a := by exact_mod_cast a_pos
  have hc : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hx : (1 : ℚ) ≤ |(c / a : ℚ)| := by
    rw [abs_of_nonneg (by positivity), one_le_div (by exact_mod_cast a_pos)]
    exact_mod_cast hac
  have sectionsInProof_2 := tow (E.z 0) R₀ (c / a) (fin 0) (by simpa using h.int 0) hx
  rw [show |((c / a : ℚ) : ℝ)| = c / a by push_cast; exact abs_of_pos (div_pos hc ha)] at sectionsInProof_2
  have lo := h.finitePlaceEqFinrank d sectionsInProof_2
  have up := h.aevalEqZero_3 d valuationLtOne_3
  have G := gam h.aevalIdentity_8 ν (2 * E.sumR) (by rw [h.aevalIdentityEqMul, h.dEqAdd]; omega)
  have H₁ : h.aevalIdentity_8.H = 1 := rfl
  simp only [show ∀ v, h.aevalIdentity_8.z v = E.z v.castSucc from fun _ => rfl, H₁, Fin.sum_univ_three,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc] at G
  have M := logBound_107 hOneBound_12 hOneBound_11 hC₁ hC₂ hValuePos_31 hC h.dEqAdd
  have lc := mul_nonneg (sq_nonneg (R₁ : ℝ)) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c) : (1 : ℝ) ≤ c))
  linarith

end ArakelovDegree
end ArithmeticProofFramework
