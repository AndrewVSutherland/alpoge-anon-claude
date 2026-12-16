import P.NumberFieldHouses.SlopeTwoReduction.NumberFieldLogCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework NumberField modularFormCard

namespace IdealBirationalCondition

variable {F : Type} [Field F] [NumberField F]

theorem finrankFinrankPosLe_2 : 2 ≤ finrankExp_3 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ cfInProof F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (cfInProof F) := Real.one_le_exp hr
  unfold finrankExp_3
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem logNonneg_3 (x : 𝓞 F) : 0 ≤ normFinrank x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem normNeZero_2 {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem normEqInfinitePlace {x : 𝓞 F} (hx : x ≠ 0) :
    intLogHeight (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold intLogHeight
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (normNeZero_2 hx)

theorem mulEqAdd_7 {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    normFinrank (a * b) = normFinrank a + normFinrank b := by
  unfold normFinrank
  rw [normEqInfinitePlace (mul_ne_zero ha hb), normEqInfinitePlace ha, normEqInfinitePlace hb, ← add_div, map_mul, Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast normNeZero_2 ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast normNeZero_2 hb)

theorem normLeHouse_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem finrankFinrankPosLe (x : 𝓞 F) : normFinrank x ≤ varLocalHeight x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold normFinrank intLogHeight varLocalHeight
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((normLeHouse_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem houseLeB {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem logBound_21 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : varLocalHeight x ≤ Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem logIdentity_79 {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end IdealBirationalCondition

open IdealBirationalCondition in
theorem expOneLeExp (h₁ : NumberFieldExpCondition_5) (h₂ : NumberFieldHouseCondition_6) : NumberFieldHouseCondition_5 := by
  intro F _ _ u hu
  obtain ⟨v, hvImpl, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v hvImpl
  have hμ : 2 ≤ finrankExp_3 F := finrankFinrankPosLe_2
  have hcu : 1 ≤ Real.exp (normFinrank u) := Real.one_le_exp (logNonneg_3 u)
  have hcvImpl : 1 ≤ Real.exp (normFinrank v) := Real.one_le_exp (logNonneg_3 v)
  obtain ⟨hUbImpl, hMem_28, hLogEqBy_26, hArtinLSeriesIdentity_5⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, hValuePos_36, -, hFlipConditionBound⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < finrankExp_3 F := by linarith
  have hOneIdentity_14 : normFinrank v ≤ Real.log (3 * finrankExp_3 F) := by
    have := hArtinLSeriesIdentity_5
    rw [mulEqAdd_7 hu hvImpl, logIdentity_79 (by positivity)] at this
    linarith
  have hExpEqBy_62 : Real.exp (normFinrank v) ≤ 3 * finrankExp_3 F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * finrankExp_3 F)]
    exact Real.exp_le_exp.mpr hOneIdentity_14
  have hPowEqPowSucc_5 : 3 * finrankExp_3 F * Real.exp (normFinrank v) ≤ 9 * finrankExp_3 F ^ 2 := by nlinarith
  have differentiableOnEqExp : Real.log (3 * finrankExp_3 F) ≤ Real.log (9 * finrankExp_3 F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero hvImpl hV, hUbImpl, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [logIdentity_79 hμ0] at hLogEqBy_26
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ finrankExp_3 F)
    linarith
  ·
    have h := logBound_21 (by nlinarith) hMem_28
    rw [logIdentity_79 (by positivity)] at h
    linarith [finrankFinrankPosLe u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hMulEqBy_8 : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * finrankExp_3 F * m := by
      intro w
      have hIccMembership := (hU w).1
      have hInlIdentity_3 := (hM w).2
      have hwu : w (u : F) ≤ m := (houseBound w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at hIccMembership hInlIdentity_3
      rw [map_mul] at hIccMembership hInlIdentity_3
      have h1 : finrankExp_3 F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : finrankExp_3 F * w (V : F) ≤ finrankExp_3 F * (9 * finrankExp_3 F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := logBound_21 (by nlinarith) (houseLeB hMulEqBy_8)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact logBound_21 (by nlinarith) (hValuePos_36.trans hPowEqPowSucc_5)
  · exact hFlipConditionBound.trans (Real.log_le_log (by positivity) hPowEqPowSucc_5)

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
