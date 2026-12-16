import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open IntermediateField
open scoped NNReal

namespace LiftAdjoinSimpleCharTheory

theorem oneLtX_2 {x : ℝ≥0} (h : logLeNatAbs x = -1) : 1 < x := by
  by_contra hx
  have := Real.log_nonpos (NNReal.coe_nonneg x) (by exact_mod_cast not_lt.mp hx)
  unfold logLeNatAbs at h
  linarith

theorem aDistinct_4 {x : ℝ≥0} (h : logLeNatAbs x = 1) : x < 1 := by
  by_contra hx
  have := Real.log_nonneg (by exact_mod_cast not_lt.mp hx : (1 : ℝ) ≤ x)
  unfold logLeNatAbs at h
  linarith

theorem logInvEq (x : ℝ≥0) : logLeNatAbs x⁻¹ = -logLeNatAbs x := by
  simp [logLeNatAbs, Real.log_inv]

theorem algebraMapEqOne_6 (cl : CardInjectiveSupportMonomialPrimes) {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (ht : ElimInrCondition L t) :
    ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ d t = 1 := by
  have := ht.char
  have : CharZero L⟮t⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮t⟯).injective
  have := ht.alg
  let x : L⟮t⟯ := ⟨t, mem_adjoin_simple_self L t⟩
  have hx : Transcendental L x := fun h => ht.trans (h.algHom (IsScalarTower.toAlgHom L L⟮t⟯ Ω))
  have htop : adjoin L {x} = ⊤ := by
    apply lift_injective
    rw [lift_adjoin_simple, lift_top]
  obtain ⟨A, hA, hAx⟩ := cl.ratFunc_38 L L⟮t⟯ x hx htop 0 1
  obtain ⟨d, hd, -⟩ := cl.ratFunc_20 L⟮t⟯ Ω A
  refine ⟨d, fun c => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω, hd, hA]
    simp
  · have := hd x
    rw [hAx, map_one] at this
    exact this

theorem algebraMapLeOne_2 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (b : FieldPointAbsoluteValueStrictData L t) (c : L) :
    b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end LiftAdjoinSimpleCharTheory

open LiftAdjoinSimpleCharTheory in
theorem mapInvInvLtOneOfOneLt : DerivativeConditionCondition := by
  intro cl ld L Ω _ _ _ t ht
  obtain ⟨d, algebraMapInProof_150, hdt⟩ := algebraMapEqOne_6 cl ht
  refine ⟨d, algebraMapInProof_150, fun b => ?_⟩
  rcases b.2.2 with hinf | ⟨c₀, hc₀⟩
  · have hbt := oneLtX_2 hinf
    have ht0Impl : t ≠ 0 := fun h => by simp [h] at hbt
    have hbu : b.1 t⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hbt
    have hValuationEqOne : ((-t) • d) t⁻¹ = t⁻¹ := by
      rw [Derivation.smul_apply, Derivation.leibniz_inv, hdt, smul_eq_mul, smul_eq_mul]
      field_simp
    have hDerivation_12 : logLeNatAbs (b.1 t⁻¹) = 1 := by
      rw [map_inv₀, logInvEq, hinf]
      norm_num
    obtain ⟨differentiableOnEqExp, hres⟩ := ld L Ω t ht b ((-t) • d) t⁻¹ (fun c => ⟨0, by simp [algebraMapInProof_150]⟩)
      (inv_ne_zero ht0Impl) hbu (by rw [hValuationEqOne])
    refine ⟨-t, differentiableOnEqExp, fun c hc => ?_, fun τ ρ h => ⟨fun _ => h, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [algebraMapInProof_150]) hValuationEqOne c hc
      refine ⟨ρ, by rw [h1, hDerivation_12, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · rw [Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt (algebraMapLeOne_2 b c) hbt), hinf] at hc
      norm_num at hc
  · have hbu := aDistinct_4 hc₀
    have hu0 : t - algebraMap L Ω c₀ ≠ 0 := fun h => by simp [h, logLeNatAbs] at hc₀
    have hValuationEqOne : ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀) = t - algebraMap L Ω c₀ := by
      rw [Derivation.smul_apply, map_sub, hdt, algebraMapInProof_150, sub_zero, smul_eq_mul, mul_one]
    obtain ⟨differentiableOnEqExp, hres⟩ := ld L Ω t ht b ((t - algebraMap L Ω c₀) • d) (t - algebraMap L Ω c₀)
      (fun c => ⟨0, by simp [algebraMapInProof_150]⟩) hu0 hbu (by rw [hValuationEqOne])
    refine ⟨t - algebraMap L Ω c₀, differentiableOnEqExp, fun c hc => ?_, fun τ ρ h => ⟨fun hinf => ?_, fun c hc => ?_⟩⟩
    · obtain ⟨ρ, h1, h2⟩ := hres (fun c => by simp [algebraMapInProof_150]) hValuationEqOne c hc
      refine ⟨ρ, by rw [h1, hc₀, mul_one], ?_⟩
      simpa [Derivation.smul_apply] using h2
    · have hle : b.1 t ≤ 1 := by
        calc b.1 t = b.1 ((t - algebraMap L Ω c₀) + algebraMap L Ω c₀) := by rw [sub_add_cancel]
          _ ≤ max (b.1 (t - algebraMap L Ω c₀)) (b.1 (algebraMap L Ω c₀)) := Valuation.map_add _ _ _
          _ ≤ 1 := max_le hbu.le (algebraMapLeOne_2 b c₀)
      exact absurd (oneLtX_2 hinf) (not_lt.mpr hle)
    · by_cases hcc : c = c₀
      · subst hcc
        exact h
      · exfalso
        have hNeInProof : c₀ - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcc)
        have hsplit : t - algebraMap L Ω c = (t - algebraMap L Ω c₀) + algebraMap L Ω (c₀ - c) := by
          rw [map_sub]
          ring
        rw [hsplit, Valuation.map_add_eq_of_lt_right _ (by rw [b.2.1 _ hNeInProof]; exact hbu), b.2.1 _ hNeInProof] at hc
        simp [logLeNatAbs] at hc

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
