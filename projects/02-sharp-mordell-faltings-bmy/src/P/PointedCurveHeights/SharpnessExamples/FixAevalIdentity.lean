import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

theorem logNonneg_92 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem mulLePow_128 {b b' c L h H d r : ℝ} (hb' : 0 ≤ b') (hb1 : b' < 1)
    (hbbImpl : b ≤ b') (hL : 0 ≤ L) (hDifferentiableOnStrictBound : L ≤ (2 * d - 2) * h + d ^ 2) (hd1Impl : 1 ≤ d) (hdr : d ≤ r)
    (hr : 2 ≤ r) (hh : 0 ≤ h) (hkeyImpl : (2 * r - 2) * h ≤ b * L + c) (hrh : r * h = d * H)
    (hH : 0 ≤ H) : (1 - b') * H ≤ r * (r ^ 2 + |c|) := by
  have h1 : b * L ≤ b' * L := mul_le_mul_of_nonneg_right hbbImpl hL
  have h2 : (2 * d - 2) * h ≤ (2 * r - 2) * h := mul_le_mul_of_nonneg_right (by linarith) hh
  have h3 : d ^ 2 ≤ r ^ 2 := by nlinarith
  have h4 : b' * L ≤ b' * ((2 * r - 2) * h + r ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hb'
  have h5 : (1 - b') * ((2 * r - 2) * h) ≤ r ^ 2 + |c| := by
    have : b' * r ^ 2 ≤ r ^ 2 := by nlinarith
    have := le_abs_self c
    nlinarith
  have h6Impl : H ≤ r * h := by rw [hrh]; nlinarith
  have h7 : r * h ≤ (2 * r - 2) * h * r := by nlinarith
  have hpos : 0 ≤ 1 - b' := by linarith
  calc (1 - b') * H ≤ (1 - b') * (r * h) := mul_le_mul_of_nonneg_left h6Impl hpos
    _ ≤ (1 - b') * ((2 * r - 2) * h * r) := mul_le_mul_of_nonneg_left h7 hpos
    _ = r * ((1 - b') * ((2 * r - 2) * h)) := by ring
    _ ≤ r * (r ^ 2 + |c|) := mul_le_mul_of_nonneg_left h5 (by linarith)

theorem notFixMax_2 (fix : NumberFieldFinrankCondition_249) (evalEqFderiv : ElimCondition_2) (fixInProof_4 : IsSquareDenCondition)
    (aevalIdentity_12 : NumberFieldFinrankCondition_69) (finSuccEquivGtScalarColumnImage : ComputableMvPolynomialCondition) (isHomogeneousEqPow_4 : NumberFieldIsSquareCondition) {a b B : ℝ} (hb : b < 1) :
    ¬ NumberFieldFinrankCondition_49 2 2 a b B := by
  intro hF
  obtain ⟨c, hc⟩ := fix 1 2 (X ^ 6 - 2) 6 a b B (by norm_num) evalEqFderiv.1 hF
  have hMaxEqLeMaxRight : 0 ≤ max b 0 := le_max_right _ _
  have hMaxEqMaxLt_4 : max b 0 < 1 := max_lt hb one_pos
  have hbbImpl : b ≤ max b 0 := le_max_left _ _
  obtain ⟨⟨u, v, hv0Impl, hvImpl, hsq, hM⟩, -⟩ := fixInProof_4 ((3 + 2 * |c|) / (1 - max b 0))
  obtain ⟨F, fractionRingMvPolynomial_13, iN, θ, hθ, hgen, hdegImpl, hh⟩ := aevalIdentity_12 u 2 two_pos
  have hFInProof_2 : (v : F) ≠ 0 := by exact_mod_cast hv0Impl
  have heq : (v : F) ^ 2 = aeval θ (X ^ 6 - 2 : ℤ[X]) := by
    have h6Impl : θ ^ 6 = (u : F) ^ 3 := by rw [← hθ]; ring
    have polynomialAeval_26 := congrArg (fun q : ℚ => (q : F)) hvImpl
    push_cast at polynomialAeval_26
    rw [map_sub, map_pow, aeval_X, map_ofNat, h6Impl, polynomialAeval_26]
  have key := hc F θ v hdegImpl hFInProof_2 heq
  have hL := logNonneg_92 F
  have hd1Impl : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hc' := le_abs_self c
  have hc0 := abs_nonneg c
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : 3 + 2 * |c| ≤ (1 - max b 0) * logHeight₁ u := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have hu0 : 0 ≤ logHeight₁ u := zero_le_logHeight₁ u
  have hbL : b * Real.log |(NumberField.discr F : ℝ)| ≤
      max b 0 * Real.log |(NumberField.discr F : ℝ)| := mul_le_mul_of_nonneg_right hbbImpl hL
  simp only [Nat.cast_one, one_mul] at key
  rcases (by omega : finrank ℚ F = 1 ∨ finrank ℚ F = 2) with hd | hd
  · have hD := finSuccEquivGtScalarColumnImage F θ hgen
    rw [hd] at hD hh
    have hD' : Real.log |(NumberField.discr F : ℝ)| ≤ 1 := by
      have h' := hD
      simp only [Nat.cast_one, mul_one, sub_self, zero_mul, zero_add, one_pow] at h'
      exact h'
    have hh' : 2 * logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 :=
      mul_le_of_le_one_right hMaxEqLeMaxRight hD'
    have : max b 0 * logHeight₁ u ≥ 0 := mul_nonneg hMaxEqLeMaxRight hu0
    nlinarith
  · have hD := isHomogeneousEqPow_4 F θ u hgen hθ hsq hd
    rw [hd] at hh
    have hh' : logHeight₁ θ = logHeight₁ u := by
      have h' := hh; push_cast at h'; linarith
    have : max b 0 * Real.log |(NumberField.discr F : ℝ)| ≤ max b 0 * (logHeight₁ u + 2) :=
      mul_le_mul_of_nonneg_left hD hMaxEqLeMaxRight
    nlinarith

theorem notFixMax (fix : NumberFieldFinrankCondition_249) (evalEqFderiv : ElimCondition_2) (fixInProof_4 : IsSquareDenCondition)
    (aevalIdentity_12 : NumberFieldFinrankCondition_69) (finSuccEquivGtScalarColumnImage : ComputableMvPolynomialCondition) {a b B : ℝ} (hb : b < 1) (r : ℕ) (hr : 2 ≤ r) :
    ¬ NumberFieldFinrankCondition_49 (2 * r - 1) r a b B := by
  intro hF
  have he : 2 * r - 1 = (2 * r - 2) + 1 := by omega
  rw [he] at hF
  have hG := evalEqFderiv.2 r (by omega)
  rw [he] at hG
  obtain ⟨c, hc⟩ := fix (2 * r - 2) r (expSymEqLogBound.comp (X ^ r)) (930 * r) a b B (by omega) hG hF
  have hMaxEqLeMaxRight : 0 ≤ max b 0 := le_max_right _ _
  have hMaxEqMaxLt_4 : max b 0 < 1 := max_lt hb one_pos
  have hbbImpl : b ≤ max b 0 := le_max_left _ _
  obtain ⟨-, z, v, hv0Impl, hvImpl, hM⟩ := fixInProof_4 (((r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1) / (1 - max b 0))
  obtain ⟨F, fractionRingMvPolynomial_13, iN, θ, hθ, hgen, hdegImpl, hh⟩ := aevalIdentity_12 z r (by omega)
  have hFInProof_2 : (v : F) ≠ 0 := by exact_mod_cast hv0Impl
  have heq : (v : F) ^ 2 = aeval θ (expSymEqLogBound.comp (X ^ r)) := by
    rw [aeval_comp, map_pow, aeval_X, hθ, ← eq_ratCast (algebraMap ℚ F) z,
      aeval_algebraMap_apply, ← hvImpl, map_pow, eq_ratCast]
  have key := hc F θ v hdegImpl hFInProof_2 heq
  have hcast : (((2 * r - 2 : ℕ)) : ℝ) = 2 * (r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at key
  have hd1Impl : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hpos : 0 < 1 - max b 0 := by linarith
  have hM' : (r : ℝ) * ((r : ℝ) ^ 2 + |c|) + 1 ≤ (1 - max b 0) * logHeight₁ z := by
    rw [div_le_iff₀ hpos] at hM; linarith
  have := mulLePow_128 hMaxEqLeMaxRight hMaxEqMaxLt_4 hbbImpl (logNonneg_92 F)
    (finSuccEquivGtScalarColumnImage F θ hgen) (by exact_mod_cast hd1Impl) (by exact_mod_cast hdegImpl) (by exact_mod_cast hr)
    (zero_le_logHeight₁ θ) key hh (zero_le_logHeight₁ z)
  linarith

theorem fixAevalIdentity : ElimConditionCondition_2 := by
  intro fix evalEqFderiv fixInProof_4 aevalIdentity_12 finSuccEquivGtScalarColumnImage isHomogeneousEqPow_4 b hb a B
  exact ⟨notFixMax_2 fix evalEqFderiv fixInProof_4 aevalIdentity_12 finSuccEquivGtScalarColumnImage isHomogeneousEqPow_4 hb,
    fun r hr => notFixMax fix evalEqFderiv fixInProof_4 aevalIdentity_12 finSuccEquivGtScalarColumnImage hb r hr⟩

end Arithmetic.MilnorWood.SharpnessExamples
