import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.HahnSeriesLaurentSeriesTheory.IsPWOIsWFTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (P : PlaceImpl k F)

omit [IrreducibleSubmoduleCondition k F] in
private theorem valueEqZero_668 {z x : F} {i : ℤ} (hi : i < P.valuationIdentity x) : P.aevalEqZero_4 z i x = 0 := by
  unfold PlaceImpl.aevalEqZero_4
  simp [hi]

omit [IrreducibleSubmoduleCondition k F] in
theorem coeffIdentity_140 {z : F} (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.powerSeriesExpand z f)
    (x : F) (i : ℤ) : (φ x).coeff i = P.aevalEqZero_4 z i x := by
  have hb : BddBelow (Function.support fun j => P.aevalEqZero_4 z j x) := by
    refine ⟨P.valuationIdentity x, fun j hj => ?_⟩
    by_contra h
    exact hj (valueEqZero_668 P (not_le.mp h))
  have hSupportEqIsWF : (Function.support fun j => P.aevalEqZero_4 z j x).IsPWO := hb.isWF.isPWO
  rw [hφ x]
  unfold PlaceImpl.powerSeriesExpand
  simp [hSupportEqIsWF]

theorem ringHomIffBind (hO : PlaceValuationIdentityCondition_9) (naturalInProof_41 : PlaceCondition_3) {z : F} (hz : P.valuationIdentity z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.powerSeriesExpand z f) (x : F) :
    x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0 := by
  rw [naturalInProof_41 k F P x]
  constructor
  · rintro (h | h) i hi
    · rw [h, map_zero, HahnSeries.coeff_zero]
    · rw [coeffIdentity_140 P φ hφ]
      exact valueEqZero_668 P (by omega)
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr (not_lt.mp fun hlt => (hO k F P z x hz hx).2 ?_)
      rw [← coeffIdentity_140 P φ hφ]
      exact h _ hlt

private noncomputable def derivationInProof_87 (D : Derivation k F F) : Derivation ℤ F F :=
  Derivation.mk' D.toLinearMap.toAddMonoidHom.toIntLinearMap fun a b => D.leibniz a b

omit [IrreducibleSubmoduleCondition k F] in
private theorem derivationIdentity_90 (D : Derivation k F F) (x : F) :
    derivationInProof_87 D x = D x := rfl

theorem ratFuncEqOne (hD : PlaceDerivationCondition) {z : F} (hz : P.valuationIdentity z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.powerSeriesExpand z f) (Φ : Frame k F) :
    ∃ δ : Derivation k F F, δ z = 1 ∧ (∀ w ∈ P.R, δ w ∈ P.R) ∧ ∀ h, Φ.D h / Φ.D z = δ h := by
  have hHahnSeriesEqAlgebraMap : ∀ j : ℤ, P.aevalEqZero_4 z j (0 : F) = 0 := fun j => by
    rw [← coeffIdentity_140 P φ hφ, map_zero, HahnSeries.coeff_zero]
  have hDz : Φ.D z ≠ 0 := by
    intro h0
    have hb : ∀ c : k, derivationInProof_87 Φ.D (algebraMap k F c) =
        algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
      rw [derivationIdentity_90, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
    have h := (hD k F P z (derivationInProof_87 Φ.D) 0 hz hb).2 Φ.x 0
    rw [derivationIdentity_90, Φ.hD, derivationIdentity_90, h0] at h
    simp only [hHahnSeriesEqAlgebraMap, zero_mul, Finset.sum_const_zero, Derivation.zero_apply, add_zero] at h
    rw [← coeffIdentity_140 P φ hφ, map_one, HahnSeries.coeff_one] at h
    simp at h
  let δ : Derivation k F F := Derivation.mk' (LinearMap.mulLeft k (Φ.D z)⁻¹ ∘ₗ Φ.D.toLinearMap)
    fun a b => by
      change (Φ.D z)⁻¹ * Φ.D (a * b) = a • ((Φ.D z)⁻¹ * Φ.D b) + b • ((Φ.D z)⁻¹ * Φ.D a)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
  have hδ : ∀ h, δ h = (Φ.D z)⁻¹ * Φ.D h := fun h => rfl
  refine ⟨δ, by rw [hδ, inv_mul_cancel₀ hDz], ?_, fun h => by rw [hδ, div_eq_inv_mul]⟩
  have hb : ∀ c : k, derivationInProof_87 δ (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
    rw [derivationIdentity_90, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
  have h1 := (hD k F P z (derivationInProof_87 δ) 0 hz hb).1
  intro w hw
  have hz1Impl : derivationInProof_87 δ z ∈ P.R := by
    rw [derivationIdentity_90, hδ, inv_mul_cancel₀ hDz]
    exact P.R.one_mem
  exact h1.2 hz1Impl w hw

end Arithmetic.FunctionFieldCurves.HahnSeriesLaurentSeriesTheory.IsPWOIsWFTheory
