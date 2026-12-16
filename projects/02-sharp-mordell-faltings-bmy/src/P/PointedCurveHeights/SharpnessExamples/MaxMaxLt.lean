import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace ArithmeticCondition_140

theorem numberFieldEqOne_4 (F : Type) [Field F] [NumberField F] (h : finrank ℚ F = 1) :
    NumberField.discr F = 1 := by
  have hb : (⊥ : Subalgebra ℚ F) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
  let f : ℚ ≃ₐ[ℚ] F :=
    ((Algebra.botEquiv ℚ F).symm.trans (Subalgebra.equivOfEq _ _ hb)).trans Subalgebra.topEquiv
  rw [← NumberField.discr_eq_discr_of_algEquiv ℚ f, Rat.numberField_discr]

theorem logNonneg_2 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := NumberField.discr_ne_zero F
  have : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs h
  exact_mod_cast this

theorem logHeightBound_64 (u : ℚ) (n : ℕ) (hn : 0 < n) :
    logHeight₁ u - 2 * Real.log 2 - logHeight₁ (3 : ℚ) ≤
      logHeight₁ ((u - 3) ^ n + 1) := by
  have hw : totalWeight ℚ = 1 := by rw [totalWeight_eq_finrank, Module.finrank_self]
  have h1 := logHeight₁_add_le (u - 3) (3 : ℚ)
  have h2 := logHeight₁_sub_le ((u - 3) ^ n + 1) (1 : ℚ)
  rw [sub_add_cancel] at h1
  rw [add_sub_cancel_right, logHeight₁_pow, logHeight₁_one] at h2
  rw [hw] at h1 h2
  have h0 := zero_le_logHeight₁ (u - 3)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h1 h2
  nlinarith

theorem isSquareDen (u : ℚ) (n : ℕ) (h : IsSquare u.den) :
    IsSquare ((u - 3) ^ n + 1).den := by
  have : ((u - 3) ^ n + 1).den = u.den ^ n := by
    rw [show ((u - 3) ^ n + 1 : ℚ) = (u - 3) ^ n + ((1 : ℤ) : ℚ) by simp, Rat.add_intCast_den,
      Rat.den_pow, Rat.sub_ofNat_den]
  rw [this]
  exact h.pow n

end ArithmeticCondition_140

theorem maxMaxLt_2 : ArithmeticConditionCondition_87 := by
  intro hb hDenLeH g r hg hr β hβ α B hF
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have hn : 0 < n := by omega
  obtain ⟨s, hs⟩ := hDenLeH n r α β B hn hF
  set β' := max β 0 with hβ'
  have hMaxLtIdentity_2 : β' < 1 := max_lt hβ one_pos
  have hValueNeZero_48 : 0 ≤ β' := le_max_right _ _
  set T := (2 * |s| + 2) / (1 - β') with hT
  have hT0Impl : 0 ≤ T := div_nonneg (by positivity) (by linarith)
  obtain ⟨⟨u, v, hvImpl, huv, hsq, hM⟩, -⟩ :=
    hb.orderInProof_14 (T + 1 + 2 * Real.log 2 + logHeight₁ (3 : ℚ))
  set z : ℚ := (u - 3) ^ n + 1 with hz
  have hzlImpl : T + 1 ≤ logHeight₁ z := by
    have := ArithmeticCondition_140.logHeightBound_64 u n hn
    linarith
  have hz0Impl : z ≠ 0 := by
    intro h0
    rw [h0, logHeight₁_zero] at hzlImpl
    linarith
  obtain ⟨F, _, _, θ, hθ, hgen, hdegImpl, hFinrankIdentity⟩ := hb.subfieldsInProof z 2 two_pos
  have hValuePos_26 : θ ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hθ
    exact hz0Impl (by exact_mod_cast hθ.symm)
  have key := hs F (u : F) (v : F) θ (hdegImpl.trans hr) (by exact_mod_cast hvImpl) hValuePos_26
    (by exact_mod_cast congrArg (fun q : ℚ => (q : F)) huv)
    (by rw [hθ, hz]; simp [existsDifferentiableOnEval, map_ofNat])
  have hd := ArithmeticCondition_140.logNonneg_2 F
  have hkeyImpl : logHeight₁ θ ≤ β' * Real.log |(NumberField.discr F : ℝ)| + s :=
    key.trans (by gcongr; exact le_max_left _ _)
  have hTm : T * (1 - β') = 2 * |s| + 2 := div_mul_cancel₀ _ (by linarith)
  have hs1 : s ≤ |s| := le_abs_self s
  have hd1Impl : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases (show finrank ℚ F = 1 ∨ finrank ℚ F = 2 by omega) with h1 | h2
  · rw [ArithmeticCondition_140.numberFieldEqOne_4 F h1] at hkeyImpl
    rw [h1] at hFinrankIdentity
    simp only [Int.cast_one, abs_one, Real.log_one, mul_zero, zero_add] at hkeyImpl
    push_cast at hFinrankIdentity
    nlinarith
  · have hq := hb.polynomialInProof_24 F θ z hgen hθ (ArithmeticCondition_140.isSquareDen u n hsq) h2
    rw [h2] at hFinrankIdentity
    push_cast at hFinrankIdentity
    have h3 : β' * Real.log |(NumberField.discr F : ℝ)| ≤ β' * (logHeight₁ z + 2) :=
      mul_le_mul_of_nonneg_left hq hValueNeZero_48
    have h4 : (1 - β') * (T + 1) ≤ (1 - β') * logHeight₁ z :=
      mul_le_mul_of_nonneg_left hzlImpl (by linarith)
    nlinarith [abs_nonneg s]

end Arithmetic.MilnorWood.SharpnessExamples
