import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem gamMean : PositivityCanonConditionCondition := by
  intro hA hFactorialBound gam_3 hDr hC hP hD L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs hbig e he b
  obtain ⟨hu, ⟨w, hw, hwu⟩, -⟩ := (hA.mean L Ω t hb).valuationIdentity_2 C.N b
  obtain ⟨q, c, hq⟩ := gam_3 L Ω F t hb hg C b (r + 1) (by have := hs.card; omega)
  obtain ⟨p0, hδ, ht, hUnivGtGood⟩ := hFactorialBound L Ω F t hb hg C hbig b _ q c hq
  have hdr := hDr L Ω F t hb hg C b _ q c hq
  have hdetImpl := hD L Ω F t hb hg C r d₀ d a₀ a hs b q e c hq he
  obtain ⟨hd0Impl, hDistBound_9, -⟩ := hC L Ω t hb C.N b d₀ hs.filterInProof_3.1 hs.filterInProof_3.2 w hw hwu
  have hA0Impl : 0 ≤ ∑ j, logLeNatAbs (b.1 (c j)) := sum_nonneg fun j _ => (hq.size j).1
  have hexpImpl : ∀ x : Ω, x ≠ 0 → (b.1 x : ℝ) = Real.exp (-logLeNatAbs (b.1 x)) := fun x hx => by
    rw [logLeNatAbs, neg_neg, Real.exp_log]
    exact_mod_cast pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [map_zero, valueEqZero_57] at hwu
    exact hu.ne hwu
  have key : ∀ (x : Ω) (s : ℝ), x ≠ 0 → logLeNatAbs (b.1 x) ≤ s → ∀ y (n : ℝ≥0), b.1 (x / d₀ w * y) ≤ n →
      (b.1 y : ℝ) ≤ Real.exp (canonInProof C.N b + s) * n := fun x s hx hxs y n h => by
    have e1 : y = d₀ w / x * (x / d₀ w * y) := by field_simp
    rw [e1, map_mul, NNReal.coe_mul]
    refine mul_le_mul ?_ (by exact_mod_cast h) (by positivity) (by positivity)
    rw [map_div₀, NNReal.coe_div, hexpImpl _ hd0Impl, hexpImpl _ hx, ← Real.exp_sub, hDistBound_9]
    exact Real.exp_le_exp.2 (by linarith)
  by_cases hG : C.ValuationCondition b
  · rw [if_pos hG] at hdetImpl
    refine ⟨p0 _ (by linarith), by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_pos hG] at this
    rw [add_sub_assoc]
    exact key 1 _ one_ne_zero (by rw [map_one, valueEqZero_15]; linarith) _ _ this
  · rw [if_neg hG] at hdetImpl
    obtain ⟨p1, h2⟩ := hUnivGtGood hG
    refine ⟨p1 _ hdetImpl, by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_neg hG] at this
    rw [add_sub_assoc]
    exact key w _ hw0 (by linarith) _ _ this

end Arithmetic.FunctionFieldCurves.AutomorphismAge
