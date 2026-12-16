import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.ValuationConditionLiftCondition

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality

open NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm CoversAndRothBounds
open NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm CoversAndRothBounds

namespace torsionPointsFinitePlace

theorem exceptionalInProof {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e') :
    Exceptional e t → Exceptional e' t := fun ⟨H, h0, ⟨hd, hc⟩, hz⟩ =>
  ⟨H, h0, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem evalIff {g s : ℕ} (hs : 2 * g + 3 ≤ s) {h A : ℝ} (hA : 0 ≤ A)
    (hh : (1 - 2 / ((s : ℝ) + 1)) * h ≤ A) : h ≤ (1 + 1 / ((g : ℝ) + 1)) * A := by
  have hs' : (2 * g + 3 : ℝ) ≤ s := by exact_mod_cast hs
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hpos : (0 : ℝ) < s - 1 := by linarith
  have e : ((s : ℝ) + 1) * ((1 - 2 / ((s : ℝ) + 1)) * h) = (s - 1) * h := by
    field_simp; ring
  have key : ((s : ℝ) - 1) * h ≤ (s + 1) * A := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hh hs1.le
  have eg : (1 + 1 / ((g : ℝ) + 1)) = (g + 2) / (g + 1) := by field_simp; ring
  rw [eg, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have k1Impl := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ g + 1)
  have k2Impl := mul_nonneg hA (by linarith : (0 : ℝ) ≤ s - 2 * g - 3)
  by_contra hc
  push Not at hc
  have k3 := mul_lt_mul_of_pos_left hc hpos
  nlinarith

end torsionPointsFinitePlace

theorem torsionPointsFinitePlace : ValuationConditionLiftCondition_2 := by
  intro hP hN G G₁ G' hG hL hD hS g d torsionPoints F _ _ hr y hy
  have hP0 : ∀ S : Set (FinitePlace F), 0 ≤ primeSum S := fun S => (hP.1 F S S).1
  have hL0Impl : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    apply Real.log_nonneg
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hε0 : (0 : ℝ) ≤ 1 / ((g : ℝ) + 1) := by positivity
  rcases hN F d y hy with h0 | ⟨d', y', rfl, hy', h0Impl, h1Impl, hc, hle⟩
  · rw [h0]
    exact add_nonneg (mul_nonneg (by linarith) (add_nonneg (hP0 _) hL0Impl)) (Nat.cast_nonneg _)
  obtain ⟨s, X, hs, hsG, hfam, hspec, hAevalDistinct_7⟩ := hD (2 * g + 3) d' F y' (by omega) hy' h0Impl h1Impl
  set r := finrank ℚ F with maxInProof_116
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have hC : G (s + r) ≤ G^[9] s := by
    have h1 : s + r ≤ G^[0 + 1] s := hG.add_memInProof (x := s) (y := r) le_rfl (by simp; omega)
    exact hG.up (hG.powBoundInProof_4 h1) (by norm_num)
  unfold ArithmeticCondition_195 FamNumberFieldCondition at hS
  rcases hS s d' X hfam F y' hy' hspec with hex | hinImpl
  · exact absurd (torsionPointsFinitePlace.exceptionalInProof hC hex) hAevalDistinct_7
  rw [hc] at hinImpl
  beta_reduce at hinImpl
  rw [← maxInProof_116] at hinImpl
  set P := primeSum (finitePlace y)
  set L := Real.log |(NumberField.discr F : ℝ)|
  set C : ℝ := ((G (s + r) : ℕ) : ℝ) with hCdef
  have hCPos : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have key : (1 - 2 / ((s : ℝ) + 1)) * logHeight y' ≤ P + L + r * C := by
    have := mul_le_mul_of_nonneg_left hinImpl hr0.le
    have e1 : (r : ℝ) * ((1 - 2 / ((s : ℝ) + 1)) * (logHeight y' / r)) =
        (1 - 2 / ((s : ℝ) + 1)) * logHeight y' := by field_simp
    have e2 : (r : ℝ) * (P / r + (L / r + C)) = P + L + r * C := by field_simp; ring
    rw [e1, e2] at this
    exact this
  have hh := torsionPointsFinitePlace.evalIff hs
    (add_nonneg (add_nonneg (hP0 _) hL0Impl) (mul_nonneg hr0.le hCPos)) key
  have hnatImpl : 2 * r * G (s + r) + r ≤ G' g := by
    have a : 2 * g + 3 ≤ G₁^[1] g := by
      have := hL.1.2 g
      have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [Function.iterate_one]; nlinarith
    have b : G (s + r) ≤ G₁^[2] g := by
      have : G₁ (2 * g + 3) ≤ G₁^[2] g := by
        simpa using hL.1.1 (by simpa using a)
      exact (hC.trans hsG).trans this
    have coeffIffRange : r ≤ G₁^[2] g :=
      hL.1.up (hL.1.bLePow 0 g |>.trans' (by simpa using hr)) (by norm_num)
    have two : 2 ≤ G₁^[2] g := by
      have := hL.1.addBound_4 (G₁^[1] g)
      have : G₁ (G₁^[1] g) = G₁^[2] g := by simp [Function.iterate_succ_apply']
      omega
    have m1 : 2 * r ≤ G₁^[3] g := hL.1.mulLeMax two coeffIffRange
    have prodEqMul : 2 * r * G (s + r) ≤ G₁^[4] g := hL.1.mulLeMax m1 (hL.1.up b (by norm_num))
    have maxLeMaxRightMap : 2 * r * G (s + r) + r ≤ G₁^[5] g := hL.1.add_memInProof prodEqMul (hL.1.up coeffIffRange (by norm_num))
    exact hL.le maxLeMaxRightMap (by norm_num)
  have hPowIdentity_27 : 2 * (r : ℝ) * C + r ≤ (G' g : ℝ) := by
    rw [hCdef]; exact_mod_cast hnatImpl
  have hSubMemPow : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hFinrankEqIsIntegralClosure := mul_le_mul_of_nonneg_right hSubMemPow (mul_nonneg hr0.le hCPos)
  have hPL : 0 ≤ P + L := add_nonneg (hP0 _) hL0Impl
  calc diffHeight y ≤ logHeight y' + r := hle
    _ ≤ (1 + 1 / ((g : ℝ) + 1)) * (P + L + r * C) + r := by linarith
    _ ≤ (1 + 1 / ((g : ℝ) + 1)) * (P + L) + (G' g : ℝ) := by nlinarith

end Arithmetic.MilnorWood.TupleHeightInequality
