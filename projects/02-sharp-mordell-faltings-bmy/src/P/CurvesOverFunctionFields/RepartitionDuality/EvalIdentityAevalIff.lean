import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

theorem evalIdentityAevalIff : PlaceConditionCondition_10 := by
  intro hM hA hC hR hP k F E _ _ _ _ _ _ _ _ _ _ Q f hf
  have hz := (Q.finitePlaceEqFinrank F).evalIdentity_6 hP
  have hz0Impl : (Q.finitePlaceEqFinrank F).aevalIff_4 ≠ 0 := (Q.finitePlaceEqFinrank F).aevalIffNeZero hP
  obtain ⟨z, ratFunc_83⟩ : ∃ z, z = (Q.finitePlaceEqFinrank F).aevalIff_4 := ⟨_, rfl⟩
  rw [← ratFunc_83] at hz hz0Impl
  have hmemE : ∀ a : F, a ∈ (Q.finitePlaceEqFinrank F).R → algebraMap F E a ∈ Q.R := fun a ha =>
    ValuationSubring.mem_comap.mp ha
  have hMeromorphicOrderAtNeTop : ∀ a : F, a ≠ 0 → (Q.finitePlaceEqFinrank F).valuationIdentity a = 0 → Q.valuationIdentity (algebraMap F E a) = 0 := by
    intro a ha h0
    have ha' : algebraMap F E a ≠ 0 := (map_ne_zero _).mpr ha
    have h1 : a ∈ (Q.finitePlaceEqFinrank F).R := (hR k F _ a).mpr (Or.inr (by omega))
    have h2 : a⁻¹ ∈ (Q.finitePlaceEqFinrank F).R :=
      (hR k F _ a⁻¹).mpr (Or.inr (by rw [(Q.finitePlaceEqFinrank F).orderIdentity hM ha]; omega))
    have g1 := ((hR k E Q _).mp (hmemE a h1)).resolve_left ha'
    have g2 := ((hR k E Q _).mp (hmemE _ h2)).resolve_left (by simpa using ha')
    rw [map_inv₀, Q.orderIdentity hM ha'] at g2
    omega
  have hEIdentity_2 : 0 ≤ Q.valuationIdentity (algebraMap F E z) := by
    have h1 : z ∈ (Q.finitePlaceEqFinrank F).R := (hR k F _ z).mpr (Or.inr (by omega))
    exact ((hR k E Q _).mp (hmemE z h1)).resolve_left ((map_ne_zero _).mpr hz0Impl)
  have hfu : f = z ^ ((Q.finitePlaceEqFinrank F).valuationIdentity f) * (f * z ^ (-(Q.finitePlaceEqFinrank F).valuationIdentity f)) := by
    rw [← mul_assoc, mul_comm (z ^ _) f, mul_assoc, ← zpow_add₀ hz0Impl, add_neg_cancel, zpow_zero, mul_one]
  have hu0 : f * z ^ (-(Q.finitePlaceEqFinrank F).valuationIdentity f) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hz0Impl)
  have onePosFinrank : (Q.finitePlaceEqFinrank F).valuationIdentity (f * z ^ (-(Q.finitePlaceEqFinrank F).valuationIdentity f)) = 0 := by
    rw [hM k F _ _ _ hf (zpow_ne_zero _ hz0Impl), (Q.finitePlaceEqFinrank F).valuationIdentityIdentity hM hz0Impl, hz]
    ring
  have hE0 := hMeromorphicOrderAtNeTop _ hu0 onePosFinrank
  unfold PlaceImpl.hasDerivAtEqEta
  rw [← ratFunc_83, Int.toNat_of_nonneg hEIdentity_2]
  conv_lhs => rw [hfu]
  rw [map_mul, map_zpow₀, hM k E Q _ _ (zpow_ne_zero _ ((map_ne_zero _).mpr hz0Impl)) ((map_ne_zero _).mpr hu0),
    Q.valuationIdentityIdentity hM ((map_ne_zero _).mpr hz0Impl), hE0]
  ring

end Arithmetic.FunctionFieldCurves
