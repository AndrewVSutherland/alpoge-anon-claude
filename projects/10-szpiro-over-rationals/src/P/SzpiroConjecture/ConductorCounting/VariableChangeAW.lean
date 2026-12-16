module

public import P.SzpiroConjecture.ConductorCounting.CorollariesConductorCountCondition

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private noncomputable def variableChange_2 (w : ℤ_[p]ˣ) : VariableChange ℤ_[p] := ⟨w⁻¹, 0, 0, 0⟩

private theorem isTateFormVariableChange (W : WeierstrassCurve ℤ_[p]) (w : ℤ_[p]ˣ) (κ : KodairaSymbol)
    (h : IsTateFormImpl W κ) : IsTateFormImpl (variableChange_2 w • W) κ := by
  have hd : cubicDisc (variableChange_2 w • W) = (w : ℤ_[p]) ^ 12 * cubicDisc W := by
    simp only [cubicDisc, variableChange_2, variableChange_a₂, variableChange_a₄, variableChange_a₆]
    simp
    ring
  have hq : (variableChange_2 w • W).a₄ ^ 2 - 4 * (variableChange_2 w • W).a₂ * (variableChange_2 w • W).a₆ =
      (w : ℤ_[p]) ^ 8 * (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) := by
    simp only [variableChange_2, variableChange_a₂, variableChange_a₄, variableChange_a₆]
    simp
    ring
  rcases κ with n | _ | _ | _ | _ | n | _ | _ | _ <;>
  simp_all [IsTateFormImpl, HasCoefficientOrders, HasCuspAtOrigin, HasStarOrders, SatisfiesStarCondition,
    variableChange_2, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, variableChange_b₂, variableChange_b₆, variableChange_b₈,
    variableChange_c₄, variableChange_Δ]


private theorem valuationIdentity_222 (hT : PrimeWeierstrassCurveCondition_13)
    {W W' : WeierstrassCurve ℤ_[p]} {κ κ' : KodairaSymbol} (D : VariableChange ℚ_[p])
    (hD : D • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p]) (hu : ‖(D.u : ℚ_[p])‖ ≤ 1)
    (hΔ : W'.Δ ≠ 0) (hW : IsTateFormImpl W κ) (hW' : IsTateFormImpl W' κ') :
    κ = κ' ∧ W.Δ.valuation = W'.Δ.valuation := by
  set v : ℤ_[p] := ⟨D.u, hu⟩ with hvImpl
  have rationalInProof_3 : (v : ℚ_[p]) = D.u := rfl
  set W'' : WeierstrassCurve ℤ_[p] :=
    ⟨v * W'.a₁, v ^ 2 * W'.a₂, v ^ 3 * W'.a₃, v ^ 4 * W'.a₄, v ^ 6 * W'.a₆⟩ with hScInProof_3
  set S : VariableChange ℚ_[p] := ⟨D.u⁻¹, 0, 0, 0⟩ with hS
  have numInProof_5 : (S * D) • W.baseChange ℚ_[p] = W''.baseChange ℚ_[p] := by
    rw [mul_smul, hD]
    ext <;> simp [hS, hScInProof_3, rationalInProof_3, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
  have hAlgebraMapEqMul_2 : algebraMap ℤ_[p] ℚ_[p] ((1 : ℤ_[p]ˣ) : ℤ_[p]) = (S * D).u := by
    simp [hS, VariableChange.mul_def]
  have : IsIntegral ℤ_[p] (W.baseChange ℚ_[p]) := ⟨⟨W, rfl⟩⟩
  have : IsIntegral ℤ_[p] (W''.baseChange ℚ_[p]) := ⟨⟨W'', rfl⟩⟩
  obtain ⟨r, hr⟩ := r_integral_of_u_integral numInProof_5 hAlgebraMapEqMul_2
  obtain ⟨s, hs⟩ := s_integral_of_u_integral numInProof_5 hAlgebraMapEqMul_2
  obtain ⟨t, ht⟩ := t_integral_of_u_integral numInProof_5 hAlgebraMapEqMul_2
  have smoothCurve_4 : W'' = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W := by
    refine WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p]) ?_
    beta_reduce
    rw [← map_variableChange]
    refine numInProof_5.symm.trans ?_
    congr 1
    ext
    · rw [← hAlgebraMapEqMul_2]
      simp [VariableChange.map]
    all_goals simp [VariableChange.map, hr, hs, ht]
  have hTr : VariableChangeCondition W W'' := ⟨r, s, t, smoothCurve_4⟩
  have hValueNonneg_71 : W.Δ = W''.Δ := by simp [smoothCurve_4, variableChange_Δ]
  by_cases hp : (p : ℤ_[p]) ∣ v
  · refine absurd ?_ (hT p W W'' κ hTr hW).2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hScInProof_3]
    · simpa using hp.mul_right W'.a₁
    all_goals exact (pow_dvd_pow_of_dvd hp _).mul_right _
  · obtain ⟨w, hw⟩ : IsUnit v :=
      PadicInt.isUnit_iff.mpr (le_antisymm v.norm_le_one
        (not_lt.mp fun h => hp ((PadicInt.norm_lt_one_iff_dvd v).mp h)))
    have hscImpl : W'' = variableChange_2 w • W' := by
      ext <;> simp [variableChange_2, hScInProof_3, hw, variableChange_a₁, variableChange_a₂,
        variableChange_a₃, variableChange_a₄, variableChange_a₆]
    refine ⟨(hT p W W'' κ hTr hW).1 κ' (hscImpl ▸ isTateFormVariableChange W' w κ' hW'), ?_⟩
    have hw0 : (w : ℤ_[p]).valuation = 0 := by
      have h := PadicInt.valuation_mul w.ne_zero w⁻¹.ne_zero
      rw [Units.mul_inv, PadicInt.valuation_one] at h
      omega
    rw [hValueNonneg_71, hscImpl, variableChange_Δ]
    simp only [variableChange_2, inv_inv]
    rw [PadicInt.valuation_mul (pow_ne_zero _ w.ne_zero) hΔ, PadicInt.valuation_pow, hw0]
    simp

theorem hCHW : CorollariesConductorCountCondition_5 := by
  intro hT p _ E hE W W' κ κ' ⟨C, hC⟩ ⟨C', hC'⟩ hW hW'
  have hD : (C' * C⁻¹) • W.baseChange ℚ_[p] = W'.baseChange ℚ_[p] := by
    rw [← hC, mul_smul, inv_smul_smul, hC']
  have hΔ : ∀ {V : WeierstrassCurve ℤ_[p]} {B : VariableChange ℚ_[p]},
      B • E = V.baseChange ℚ_[p] → V.Δ ≠ 0 := by
    intro V B hB h0
    have h := congr_arg WeierstrassCurve.Δ hB
    simp [WeierstrassCurve.baseChange, variableChange_Δ, map_Δ, h0, hE] at h
  set D := C' * C⁻¹ with nextCoeffInProof
  rcases le_or_gt ‖(D.u : ℚ_[p])‖ 1 with hu | hu
  · exact valuationIdentity_222 hT D hD hu (hΔ hC') hW hW'
  · have hu' : ‖(D⁻¹.u : ℚ_[p])‖ ≤ 1 := by
      change ‖((D.u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1
      rw [Units.val_inv_eq_inv_val, norm_inv]
      exact inv_le_one_of_one_le₀ hu.le
    have h := valuationIdentity_222 hT D⁻¹ (by rw [← hD, inv_smul_smul]) hu' (hΔ hC) hW' hW
    exact ⟨h.1.symm, h.2.symm⟩

end Corollaries.ConductorCount
