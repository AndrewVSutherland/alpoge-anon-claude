import P.PointedCurveHeights.CurvesDiscsAndForms.PlaneModel
import P.PointedCurveHeights.CurvesDiscsAndForms.PosExistsNatOneDivLt2

open NumberField Height Module Arithmetic.V.EffectiveForm

namespace Arithmetic.MilnorWood.PlaneCurves
open GenusImpl

theorem logHeightNonnegSupport {δ r r' : ℕ} {ε ε' B B' : ℝ} (h : NumberFieldFinrankCondition_68 δ r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : NumberFieldFinrankCondition_68 δ r' ε' B' := by
  intro F _ _ hF G x hG hs hx
  refine (h F (hF.trans hr) G x hG hs hx).trans ?_
  have p := logHeight_nonneg fun m : G.support => G.coeff m
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem jumpInProof_23 (finsuppEqAdd : GenusMaxCondition) {H : ℕ → ℕ} (hH : ValuationCondition H)
    (h : ∀ s g, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (H s)) {s δ : ℕ} (three : 3 ≤ δ) (hδ : δ ≤ s) :
    NumberFieldFinrankCondition_68 δ s (1 / (s + 1)) (jump H s) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 3 * s ^ 2 * (s + 1) := ⟨_, rfl⟩
  have pos : 0 < genusImpl δ := Nat.choose_pos (by omega)
  have sq : genusImpl δ ≤ s ^ 2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) 2)
  have st : 3 * s ≤ t := by nlinarith [pow_pos (show 0 < s by omega) 2]
  have gt : genusImpl δ ≤ t := by nlinarith
  have t1 : (1 : ℝ) ≤ t + 1 := by simp
  refine logHeightNonnegSupport (finsuppEqAdd δ t _ _ three (by positivity) ((div_le_one (by positivity)).2 t1) (h t _ pos gt))
    (by omega) ?_ ?_
  · have a : (3 : ℝ) ≤ δ := by exact_mod_cast three
    have b : (δ : ℝ) ≤ s := by exact_mod_cast hδ
    have c : ((δ : ℝ) - 1) ^ 2 ≤ (s : ℝ) ^ 2 := by nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ht]
    push_cast
    nlinarith
  · have existsSubalgebraIsAlgebraic : t ≤ H^[1] s := by
      refine le_trans ?_ (hH.powBoundInProof_33 (i := 0) (x := s + 2) (y := 5) le_rfl (by simp; omega))
      calc t = 3 * s ^ 2 * (s + 1) := ht
        _ ≤ (s + 2) ^ 2 * (s + 2) ^ 2 * (s + 2) := by gcongr <;> nlinarith
        _ = (s + 2) ^ 5 := by ring
    have up : ∀ {x i : ℕ}, x ≤ H^[i] t → x ≤ H^[i + 1] s := fun {x i} hx => hx.trans (hH.powBoundInProof_32 i existsSubalgebraIsAlgebraic)
    have a : small (genusImpl δ) ≤ H^[7] s := up (addLeFactorial hH gt).2
    have b : (3 * δ) ^ 7 ≤ H^[7] s := hH.up (hH.derivIdealSheafIterate_pow_le (i := 1) (by omega) (by omega)) (by norm_num)
    have c := hH.add_memInProof (hH.add_memInProof b b) (hH.add_memInProof a a)
    have d := hH.add_memInProof (hH.up (hH.powBoundInProof_4 existsSubalgebraIsAlgebraic) (by norm_num : 1 + 1 ≤ 10)) (hH.mulLeMax (hH.up existsSubalgebraIsAlgebraic (by norm_num)) c)
    have e := (hH.up d (by norm_num : 10 + 1 ≤ 99 ^ 1)).trans (hH.powLeJump (by norm_num) s)
    rw [← two_mul, ← two_mul] at e
    rw [max_eq_left (by positivity)]
    exact_mod_cast e

theorem threeExistsNatOneDivLt {H : ℕ → ℕ} (h : ∀ s δ, 3 ≤ δ → δ ≤ s → NumberFieldFinrankCondition_68 δ s (1 / (s + 1)) (H s)) :
    ArithmeticCondition_103 := by
  intro δ r three ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, logHeightNonnegSupport (h (δ + r + n) δ three (by omega)) (by omega) (le_trans ?_ hn.le) le_rfl⟩
  gcongr
  omega

end Arithmetic.MilnorWood.PlaneCurves
